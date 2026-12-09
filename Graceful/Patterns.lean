import Graceful.Concentration

/-! Colour requirements on a finite system of placements. Weights may have
either sign. Each index of the product represents one independent draw. -/
noncomputable section
namespace RandomTree.Colour
open Finset Function Real
variable {I A E J : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype E] [Fintype J]

structure Test (I A E : Type) where
  slots : E → Finset I
  want : E → I → A
  weight : E → ℝ

def hit (s : Finset I) (a x : I → A) : ℝ := if ∀ i ∈ s, x i = a i then 1 else 0

def score (T : Test I A E) (x : I → A) :=
  ∑ e, T.weight e * hit (T.slots e) (T.want e) x

def exposure (T : Test I A E) (i : I) :=
  ∑ e, if i ∈ T.slots e then |T.weight e| else 0

def forecast (P : I → Law A) (T : Test I A E) :=
  ∑ e, T.weight e * ∏ i ∈ T.slots e, (P i).mass (T.want e i)

variable (P : I → Law A)

omit [DecidableEq A] in
theorem mean_sum (p : Law A) (f : A → E → ℝ) :
    mean p (fun a => ∑ e, f a e) = ∑ e, mean p (fun a => f a e) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

theorem mean_hit (s : Finset I) (a : I → A) :
    mean (product P) (hit s a) = ∏ i ∈ s, (P i).mass (a i) := by
  let r := fun i b => if i ∈ s then (if b = a i then (1:ℝ) else 0) else 1
  have he (x : I → A) : hit s a x = ∏ i, r i (x i) := by
    unfold hit
    split
    next h =>
      symm
      apply prod_eq_one
      intro i _
      by_cases hi : i ∈ s
      · simp [r,hi,h i hi]
      simp [r,hi]
    next h =>
      push_neg at h
      obtain ⟨i,hi,hn⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp [r,hi,hn])).symm
  have hh (i : I) : (∑ b, (P i).mass b * r i b) =
      if i ∈ s then (P i).mass (a i) else 1 := by
    by_cases hi : i ∈ s
    · simp [r,hi]
    simp [r,hi,(P i).total]
  simp only [mean,product,he,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => (P i).mass b * r i b)]
  simp [hh,prod_ite]

theorem mean_score (T : Test I A E) :
    mean (product P) (score T) = forecast P T := by
  unfold score forecast
  rw [mean_sum]
  exact sum_congr rfl fun e _ => by rw [mul,mean_hit]

omit [Fintype A] in
theorem hit_change (s : Finset I) (a x : I → A) (i : I) (u v : A) :
    |hit s a (update x i u) - hit s a (update x i v)| ≤ if i ∈ s then (1:ℝ) else 0 := by
  by_cases hi : i ∈ s
  · rw [if_pos hi]
    unfold hit
    split <;> split <;> norm_num
  have he : (∀ j ∈ s, update x i u j = a j) ↔ (∀ j ∈ s, update x i v j = a j) := by
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    have hn : j ≠ i := by rintro rfl; exact hi hj
    rw [update_of_ne hn,update_of_ne hn]
  simp only [hit,he,if_neg hi,sub_self,abs_zero,le_refl]

omit [Fintype A] in
theorem changes_score (T : Test I A E) : Changes (score T) (exposure T) := by
  intro i x a b
  rw [score,score,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro e _
  rw [← mul_sub,abs_mul]
  refine (mul_le_mul_of_nonneg_left (hit_change _ _ _ _ _ _) (abs_nonneg _)).trans_eq ?_
  split <;> simp

omit [Fintype I] [Fintype A] [DecidableEq A] in
theorem edits {F : (I → A) → ℝ} {c : I → ℝ} (hc : Changes F c)
    (x y : I → A) (D : Finset I) (he : ∀ i ∉ D, x i = y i) :
    |F y - F x| ≤ ∑ i ∈ D, c i := by
  induction D using Finset.induction_on generalizing y with
  | empty =>
    rw [show x = y from funext fun i => he i (by simp),sub_self,abs_zero,sum_empty]
  | @insert i D hn ih =>
    have ha : |F y - F (update y i (x i))| ≤ c i := by
      simpa only [update_eq_self] using hc i y (y i) (x i)
    have hb := ih (update y i (x i)) (by
      intro j hj
      by_cases hh : j = i
      · subst j; rw [update_self]
      rw [update_of_ne hh]
      exact he j (by simp [hj,hh]))
    rw [sum_insert hn]
    exact (abs_sub_le _ _ _).trans (add_le_add ha hb)

end RandomTree.Colour
