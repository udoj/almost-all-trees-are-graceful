import Graceful.Rounding
import Graceful.Transfer

/-! Random restrictions of placements. Token vertices may have deterministic
colours. Each numerical resource is sampled once, even when several roles
have different colour requirements for it. -/
noncomputable section
namespace RandomTree.Restricted
open Finset Colour Rounding Real
open scoped Classical
variable {V E A J : Type} [DecidableEq V] [DecidableEq A] [Fintype V]
  [Fintype E] [Fintype A] [Fintype J]
  (s : E → Finset V) (a : E → V → A) (x : E → ℝ) (P : V → Law A)

def Accepts (y : V → A) (e : E) := ∀ i ∈ s e, y i = a e i
def keep (y : V → A) (e : E) := if Accepts s a y e then x e else 0
def testAt (i : V) (b : A) : Test V A E where
  slots e := (s e).erase i
  want := a
  weight e := if i ∈ s e ∧ a e i = b then x e else 0

def testGoal (N : ℝ) (c : E → ℝ) : Test V A E where
  slots := s
  want := a
  weight e := x e * c e / N

def tests (N : ℝ) (C : J → E → ℝ) : (V × A) ⊕ J → Test V A E :=
  Sum.elim (fun ib => testAt s a x ib.1 ib.2) (fun j => testGoal s a x N (C j))

def nominal (e : E) := x e * ∏ i ∈ s e, (P i).mass (a e i)

omit [Fintype A] in
theorem testAt_score (y : V → A) (i : V) :
    Colour.score (testAt s a x i (y i)) y = load s (keep s a x y) i := by
  apply sum_congr rfl
  intro e _
  simp only [testAt,Colour.hit,inc,keep]
  by_cases hi : i ∈ s e
  · have hh : Accepts s a y e ↔ (a e i = y i ∧ ∀ j ∈ (s e).erase i, y j = a e j) := by
      constructor
      · intro he
        exact ⟨(he i hi).symm,fun j hj => he j (mem_erase.mp hj).2⟩
      rintro ⟨hu,hv⟩ j hj
      by_cases hn : j = i
      · subst j; exact hu.symm
      exact hv j (mem_erase.mpr ⟨hn,hj⟩)
    simp only [hi,true_and,if_true,mul_one,hh]
    split_ifs <;> first | tauto | ring
  simp [hi]

omit [DecidableEq A] [DecidableEq V] [Fintype V] in
theorem testGoal_forecast (N : ℝ) (c : E → ℝ) :
    forecast P (testGoal s a x N c) = (∑ e, nominal s a x P e * c e)/N := by
  simp only [forecast,testGoal,nominal,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro e _
  ring

omit [Fintype A] in
theorem testGoal_score (N : ℝ) (y : V → A) (c : E → ℝ) :
    Colour.score (testGoal s a x N c) y = (∑ e, keep s a x y e * c e)/N := by
  simp only [Colour.score,Colour.hit,testGoal,keep,Accepts,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro e _
  split <;> ring

variable {s a x P} {N B D L : ℝ}

omit [Fintype V] [Fintype A] in
theorem testAt_exposure (hx : ∀ e, 0 ≤ x e) (hb : 0 ≤ B)
    (hp : ∀ i j, i ≠ j → link s x i j ≤ B) (a : E → V → A) (i : V) (b : A) (j : V) :
    exposure (testAt s a x i b) j ≤ B := by
  by_cases h : i = j
  · subst j
    simpa [exposure,testAt] using hb
  refine le_trans ?_ (hp i j h)
  apply sum_le_sum
  intro e _
  by_cases hi : i ∈ s e <;> by_cases hj : j ∈ s e <;> by_cases ha : a e i = b <;>
    simp [inc,testAt,hi,hj,ha,Ne.symm h,hx e,abs_of_nonneg (hx e)]

omit [Fintype V] [Fintype A] [DecidableEq A] in
theorem testGoal_exposure (hx : ∀ e, 0 ≤ x e) (hn : 0 < N) (hd : 0 ≤ D)
    (hl : ∀ i, load s x i ≤ L) (a : E → V → A)
    {c : E → ℝ} (hc : ∀ e, c e ∈ Set.Icc (0:ℝ) D) (i : V) :
    exposure (testGoal s a x N c) i ≤ L*D/N := by
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hl i) hd) hn.le)
  rw [load,sum_mul,div_eq_mul_inv,sum_mul]
  apply sum_le_sum
  intro e _
  by_cases hi : i ∈ s e
  · simp only [testGoal,hi,if_true,inc,mul_one]
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (hx e) (hc e).1) hn.le),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc e).2 (hx e))
      (inv_nonneg.mpr hn.le)
  simp [testGoal,hi,inc]

theorem failure_tests {K : Type} [Fintype K] (P : V → Law A) (T : K → Test V A E)
    (hn : 0 < N) (hs : (Fintype.card V:ℝ) ≤ N) (hb : 0 < B)
    (hp : ∀ k i, exposure (T k) i ≤ B/N) {δ : ℝ} (hd : 0 < δ) :
    prob (product P) (fun y => ¬ Accurate P T (fun _ => δ) y) ≤
      (Fintype.card K:ℝ)*2*exp (-(δ^2)*N/(2*B^2)) := by
  let t := δ*N/B^2
  refine (Colour.simultaneous P T (fun _ => δ) (fun _ => t)
    (fun _ => by unfold t;positivity)).trans ?_
  have hu (k : K) (_ : k ∈ univ) :
      Colour.cost (T k) δ t ≤ 2*exp (-(δ^2)*N/(2*B^2)) := by
    have h₁ (i : V) : 0 ≤ exposure (T k) i :=
      sum_nonneg fun _ _ => by split <;> simp
    have h₂ := sum_le_sum (s:=univ) (fun i _ => pow_le_pow_left₀ (h₁ i) (hp k i) 2)
    rw [sum_const,nsmul_eq_mul,card_univ] at h₂
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    apply exp_le_exp.mpr
    refine le_trans (sub_le_sub_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 2)) _) ?_
    apply le_of_eq
    unfold t
    field_simp
    ring
  refine (sum_le_sum hu).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,mul_assoc]

end RandomTree.Restricted
