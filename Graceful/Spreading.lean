import Graceful.Comparisons

noncomputable section
namespace RandomTree.Fractional
open Finset
open scoped Classical
variable {I E J : Type} [Fintype I] [Fintype E] [Fintype J] [DecidableEq J]
  {A : E → I → ℝ} {π : I → J} {O : Finset I}

def shortfall (A : E → I → ℝ) (u : E → ℝ) (i : I) := 1 - loads A u i

def extra (A : E → I → ℝ) (σ : I → E → ℝ) (i l : I) := loads A (σ i) l - basis i l

/-- For each slot i, use a distribution of paths going through i. All the
other slots in these paths must be ordinary. A pointwise deficit bound
is needed only on the exceptional slots. -/
structure Spread (A : E → I → ℝ) (O : Finset I) (δ : ℝ) where
  u : E → ℝ
  σ : I → E → ℝ
  B : ℝ
  b : ℝ
  L : ℝ
  R : ℝ
  hL : 0 ≤ L
  hb : 0 ≤ b
  budget : B*L+b*R ≤ δ
  slack : ∀ i, 0 ≤ shortfall A u i
  total : ∑ i ∈ O, shortfall A u i ≤ B
  exceptional : ∀ i ∉ O, shortfall A u i ≤ b
  nonneg : ∀ i e, 0 ≤ σ i e
  through : ∀ i l, 0 ≤ extra A σ i l
  localize : ∀ i l, l ∉ O → extra A σ i l = 0
  ordinary : ∀ i ∈ O, ∀ l, extra A σ i l ≤ L
  rare : ∀ l, ∑ i ∈ Oᶜ, extra A σ i l ≤ R

variable {δ : ℝ} (p : Spread A O δ)

def Spread.filled : E → ℝ := p.u + ∑ i, shortfall A p.u i • p.σ i

omit [Fintype J] [DecidableEq J] in
theorem Spread.increase (e : E) : p.u e ≤ p.filled e := by
  rw [filled,Pi.add_apply,sum_apply]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (p.slack i) (p.nonneg i e))

omit [Fintype J] [DecidableEq J] in
theorem Spread.excess_eq (l : I) :
    loads A p.filled l - 1 = ∑ i, shortfall A p.u i * extra A p.σ i l := by
  rw [filled,map_add,map_sum,Pi.add_apply,sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,extra,mul_sub,sum_sub_distrib]
  have h : (∑ i, shortfall A p.u i * basis i l) = 1 - loads A p.u l := by
    simp [basis,shortfall]
  rw [h]
  ring

omit [Fintype J] [DecidableEq J] in
theorem Spread.exact_outside (l : I) (h : l ∉ O) : loads A p.filled l = 1 := by
  apply sub_eq_zero.mp
  rw [p.excess_eq]
  exact sum_eq_zero fun i _ => by rw [p.localize i l h,mul_zero]

omit [Fintype J] [DecidableEq J] in
theorem Spread.bound (l : I) : |loads A p.filled l - 1| ≤ δ := by
  rw [p.excess_eq,abs_of_nonneg (sum_nonneg fun i _ => mul_nonneg (p.slack i) (p.through i l))]
  rw [← sum_add_sum_compl O]
  apply le_trans _ p.budget
  apply add_le_add
  · apply le_trans _ (mul_le_mul_of_nonneg_right p.total p.hL)
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (p.ordinary i hi l) (p.slack i)
  apply le_trans _ (mul_le_mul_of_nonneg_left (p.rare l) p.hb)
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (p.exceptional i (mem_compl.mp hi)) (p.through i l)

omit [Fintype J] [DecidableEq J] in
theorem Spread.excess_mass {r : ℝ}
    (hslots : (Fintype.card I:ℝ) = 5*r)
    (hmat : ∀ e, ∑ i, A e i = 5)
    (hprob : ∀ i, ∑ e, p.σ i e = 1) :
    (∑ e, p.filled e) - r = 4/5 * ∑ i, shortfall A p.u i := by
  have h : ∑ i, shortfall A p.u i = 5*r - (∑ e, p.u e)*5 := by
    simp only [shortfall,load_eq,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      mul_one,hslots]
    rw [sum_comm,sum_mul]
    simp only [← mul_sum,hmat]
  have hf : ∑ e, p.filled e = (∑ e, p.u e) + ∑ i, shortfall A p.u i := by
    simp only [filled,Pi.add_apply,sum_add_distrib,sum_apply,Pi.smul_apply,smul_eq_mul]
    congr 1
    rw [sum_comm]
    simp only [← mul_sum,hprob,mul_one]
  linarith only [h,hf]

theorem repair_mass (W : Comparisons A π O) {q : J → ℝ} {r a C M : ℝ}
    (hM : 0 ≤ M) (hd : 0 ≤ δ) (ha : 0 ≤ a)
    (mat : ∀ e j, ∑ i ∈ fiber π j, A e i = q j)
    (size : ∀ j, ((fiber π j).card:ℝ) = r*q j)
    (v : E → ℝ) (hv : ∑ e, v e = 1)
    (hl : ∀ i, |loads A v i| ≤ a) (hv₀ : ∀ i ∉ O, loads A v i = 0)
    (cost : |(∑ e, p.filled e) - r| ≤ M)
    (floor : ∀ e, M*|v e| + (δ+M*a)*(W.rate * (2*(Fintype.card I:ℝ)) * W.uses e) ≤ p.u e)
    (cap : ∀ e, 2*p.filled e ≤ C) :
    ∃ u ∈ box E C, loads A u = 1 := by
  apply correct_mass W.transfers mat size p.filled v hv hl hv₀ p.bound p.exact_outside cost _ cap
  intro e
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (W.traffic_le e) (by positivity))).trans
    ((floor e).trans (p.increase e))

end RandomTree.Fractional
