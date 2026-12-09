import Graceful.BoxDeletion

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
open Rounding Restricted
variable {G : SimpleGraph (V m)} {z : V m} {Λ : Layout G z k r s b K t}
    {W : FixedPart Λ n} {I : Type} [Fintype I] {a : ℝ} {L : ℕ}

namespace Family
variable (B : Family W I a L)

omit [Fintype I] in
theorem pair_inc (x y : Resource (m+1)) (e : B.Row) :
    inc B.use x e * inc B.use y e = mark (x ∈ B.use e ∧ y ∈ B.use e) := by
  unfold inc mark
  split_ifs <;> norm_num <;> tauto

theorem link_eq (x y : Resource (m+1)) : link B.cat.use B.wt x y =
    ∑ e, B.wt e * mark (x ∈ B.use e ∧ y ∈ B.use e) := by
  change link B.use B.wt x y = _
  simp only [link,Rounding.load,mul_assoc,B.pair_inc]

theorem link_ticket (ht : ∀ v, B.tickets v ≤ 1) (ha : 0 ≤ a) (v : V m) (x : Index m) :
    link B.cat.use B.wt (.inl v) (.inr x) ≤ L*(2*a) := by
  rw [B.link_eq]
  simp only [B.ticket,B.uses]
  apply le_trans (B.upper _ (fun i f => mark (B.token i = v ∧ occurs G (B.part i) x f))
    (fun _ _ => mark_nn _) (fun _ => le_rfl))
  have he (i) : mean (product (B.P i))
      (fun f => mark (B.token i = v ∧ occurs G (B.part i) x f)) ≤
        mark (B.token i = v)*(L*(2*a)) := by
    by_cases he' : B.token i = v
    · simp only [he',true_and,yes trivial,one_mul]
      exact ((B.spread i).occurs G (B.part i) x).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (B.size i)) (by positivity))
    simp [he',mark,constant]
  have h := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (he i) (B.pos i)
  simp only [← mul_assoc _ _ ((L:ℝ)*(2*a)),← sum_mul] at h
  exact h.trans (mul_le_of_le_one_left (by positivity) (ht v))

theorem link_slots (ht : ∀ v, B.tickets v ≤ 1) {x y : Index m} (hne : x ≠ y) :
    link B.cat.use B.wt (.inr x) (.inr y) ≤ (m+1:ℕ)*((L:ℝ)^2*(2*a)^2) := by
  rw [B.link_eq]
  simp only [B.uses]
  apply le_trans (B.upper _ (fun i f => mark (occurs G (B.part i) x f ∧ occurs G (B.part i) y f))
    (fun _ _ => mark_nn _) (fun _ => le_rfl))
  apply le_trans _ (mul_le_mul_of_nonneg_right (B.total ht) (by positivity : 0 ≤ (L:ℝ)^2*(2*a)^2))
  rw [sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (B.pos _)
  exact ((B.spread i).both G _ hne).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr (B.size i)) 2) (sq_nonneg _))

theorem link_le (ht : ∀ v, B.tickets v ≤ 1) (ha : 0 ≤ a)
    (x y : Resource (m+1)) (hne : x ≠ y) :
    link B.cat.use B.wt x y ≤ L*(2*a)+(m+1:ℕ)*((L:ℝ)^2*(2*a)^2) := by
  rcases x with v|x <;> rcases y with w|y
  · rw [B.link_eq]
    have he (e : B.Row) : ¬(Sum.inl v ∈ B.use e ∧ Sum.inl w ∈ B.use e) :=
      fun h => hne (congrArg Sum.inl (((B.ticket _ _).mp h.1).symm.trans ((B.ticket _ _).mp h.2)))
    simp only [no (he _),mul_zero,sum_const_zero]
    positivity
  · exact (B.link_ticket ht ha v y).trans (le_add_of_nonneg_right (by positivity))
  · have hh : link B.cat.use B.wt (.inr x) (.inl w) = link B.cat.use B.wt (.inl w) (.inr x) := by
      rw [B.link_eq,B.link_eq];simp only [and_comm]
    rw [hh]
    exact (B.link_ticket ht ha w x).trans (le_add_of_nonneg_right (by positivity))
  exact (B.link_slots ht (fun h => hne (congrArg Sum.inr h))).trans
    (le_add_of_nonneg_left (by positivity))

theorem token_le (ht : ∀ v, B.tickets v ≤ 1-δ) (v : V m) (c : Hue) :
    request B.cat.use B.cat.want B.wt (.inl v) c ≤ (1-δ)*fixed.mass c := by
  change (∑ e, if Sum.inl v ∈ B.use e ∧ (0:Hue) = c then B.wt e else 0) ≤ _
  by_cases hc : c = 0
  · subst c
    simp only [and_true,B.ticket,fixed,if_true,mul_one]
    have h := B.upper (fun e => mark (B.token e.val.1 = v)) (fun i _ => mark (B.token i = v))
      (fun _ _ => mark_nn _) (fun _ => le_rfl)
    simp only [eval,constant] at h
    simpa [mark,mul_ite] using h.trans (ht v)
  simp [fixed,hc,Ne.symm hc]

end Family

end RandomTree.Supply.Box
