import Graceful.Independent

/-! Bounded differences for a finite product of possibly different colour laws. -/
noncomputable section
namespace RandomTree.Colour
open Finset Function Real
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
  (P : I → Law A) {F : (I → A) → ℝ} {c : I → ℝ}

def Depends (s : Finset I) (F : (I → A) → ℝ) :=
  ∀ x y, (∀ i ∈ s, x i = y i) → F x = F y

def Changes (F : (I → A) → ℝ) (c : I → ℝ) :=
  ∀ i x a b, |F (update x i a) - F (update x i b)| ≤ c i

theorem mean_gap {p : Law A} {f g : A → ℝ} {d : ℝ} (h : ∀ a, |f a - g a| ≤ d) :
    |mean p f - mean p g| ≤ d := by
  have hu := mono p (fun a => (abs_sub_le_iff.mp (h a)).1)
  have hv := mono p (fun a => (abs_sub_le_iff.mp (h a)).2)
  rw [sub,constant] at hu hv
  exact abs_sub_le_iff.mpr ⟨hu,hv⟩

def smooth (P : I → Law A) (i : I) (F : (I → A) → ℝ) (x : I → A) :=
  mean (P i) (fun a => F (update x i a))

omit [Fintype I] in
theorem smooth_changes (i : I) (h : Changes F c) : Changes (smooth P i F) c := by
  intro j x a b
  apply mean_gap
  intro z
  by_cases hj : j = i
  · subst j
    simp only [update_idem,sub_self,abs_zero]
    exact le_trans (abs_nonneg _) (h i x a b)
  rw [update_comm hj,update_comm hj]
  exact h j _ a b

omit [Fintype I] in
theorem smooth_depends {s : Finset I} {i : I} (h : Depends (insert i s) F) :
    Depends s (smooth P i F) := by
  intro x y he
  apply congrArg (mean (P i))
  funext a
  apply h
  intro j hj
  by_cases hn : j = i
  · subst j; simp only [update_self]
  rw [update_of_ne hn,update_of_ne hn]
  exact he j ((mem_insert.mp hj).resolve_left hn)

theorem mgf_aux (s : Finset I) (h : Changes F c) (hd : Depends s F) :
    mean (product P) (fun x => exp (F x - mean (product P) F)) ≤
      exp (∑ i ∈ s, (c i)^2/2) := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    rw [sum_empty,exp_zero]
    have he (x : I → A) : mean (product P) F = F x := by
      rw [show F = fun _ => F x from funext fun y => hd y x (by simp),constant]
    have eq : (fun x => exp (F x - mean (product P) F)) = fun _ => (1:ℝ) :=
      funext fun x => by rw [he x,sub_self,exp_zero]
    rw [eq,constant]
  | @insert i s hn ih =>
    let G := smooth P i F
    have hG : mean (product P) G = mean (product P) F := resample P i F
    have hh := ih (smooth_changes P i h) (smooth_depends P hd)
    rw [sum_insert hn,exp_add,← resample P i (fun x => exp (F x - mean (product P) F))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (exp_pos _).le)
    rw [← mul]
    apply mono
    intro x
    have hu := symmetrize (P i) (fun a => F (update x i a)) (h i x)
    change mean (P i) (fun a => exp (F (update x i a) - G x)) ≤ _ at hu
    rw [hG,mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (exp_pos _).le)
    rw [← mul]
    apply mono
    intro a
    rw [← exp_add]
    exact le_of_eq (congrArg exp (by ring))

theorem mgf (h : Changes F c) (t : ℝ) :
    mean (product P) (fun x => exp (t*(F x - mean (product P) F))) ≤
      exp (t^2 * (∑ i, (c i)^2) / 2) := by
  have hc : Changes (fun x => t * F x) (fun i => |t| * c i) := by
    intro i x a b
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (h i x a b) (abs_nonneg _)
  have hu := mgf_aux P univ hc (fun x y he => congrArg (fun z => t * F z) (funext fun i => he i (mem_univ _)))
  simp only [mul,← mul_sub,mul_pow,sq_abs,div_eq_mul_inv,← sum_mul,← mul_sum] at hu
  simpa only [div_eq_mul_inv] using hu

theorem upper (h : Changes F c) {t : ℝ} (ht : 0 ≤ t) (b : ℝ) :
    mean (product P) (fun x => if b ≤ F x - mean (product P) F then (1:ℝ) else 0) ≤
      exp (t^2 * (∑ i, (c i)^2) / 2 - t*b) := by
  rw [Real.exp_sub,le_div_iff₀ (exp_pos _),mul_comm,← mul]
  refine le_trans ?_ (mgf P h t)
  apply mono
  intro x
  split
  next hh =>
    rw [mul_one]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh ht)
  rw [mul_zero]
  exact (exp_pos _).le

theorem two_sided (h : Changes F c) {t : ℝ} (ht : 0 ≤ t) (b : ℝ) :
    mean (product P) (fun x => if b ≤ |F x - mean (product P) F| then (1:ℝ) else 0) ≤
      2 * exp (t^2 * (∑ i, (c i)^2) / 2 - t*b) := by
  have hh : Changes (fun x => (-1:ℝ)*F x) c := by
    intro i x a b
    rw [← mul_sub,abs_mul,abs_neg,abs_one,one_mul]
    exact h i x a b
  rw [two_mul]
  refine le_trans ?_ (add_le_add (upper P h ht b) (upper P hh ht b))
  rw [← add,mul]
  apply mono
  intro x
  by_cases hu : 0 ≤ F x - mean (product P) F
  · rw [abs_of_nonneg hu]
    split <;> split <;> norm_num
  rw [abs_of_neg (lt_of_not_ge hu),← neg_one_mul, mul_sub]
  split <;> split <;> norm_num

end RandomTree.Colour
