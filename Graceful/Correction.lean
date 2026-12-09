import Graceful.Trimming

/-! A linear correction supported on the ordinary resources.
The targets t can be different in each part. No sign is imposed on the
transfers, and their cost is measured separately on each edge. -/

noncomputable section
namespace RandomTree.Fractional
open Finset
open scoped Classical
variable {I E J : Type} [Fintype I] [Fintype E] [Fintype J] [DecidableEq J]
  {A : E → I → ℝ} {π : I → J} {O : Finset I}

structure Transfers (A : E → I → ℝ) (π : I → J) (O : Finset I) where
  t : J → I → ℝ
  move : I → E → ℝ
  acts : ∀ i ∈ O, ∀ l, loads A (move i) l = (if i = l then 1 else 0) - t (π i) l

def Transfers.traffic (D : Transfers A π O) (e : E) := ∑ i ∈ O, |D.move i e|

theorem Transfers.route (D : Transfers A π O) {h : I → ℝ} {b : ℝ}
    (hz : ∀ i ∉ O, h i = 0) (hp : ∀ j, ∑ i ∈ fiber π j, h i = 0)
    (hb : ∀ i, |h i| ≤ b) :
    ∃ u, loads A u = h ∧ ∀ e, |u e| ≤ b * D.traffic e := by
  refine ⟨∑ i ∈ O, h i • D.move i,?_,?_⟩
  · ext l
    rw [map_sum,sum_apply]
    have ht : (∑ i, h i * D.t (π i) l) = 0 := by
      rw [← sum_fiberwise univ π]
      apply sum_eq_zero
      intro j _
      change ∑ i ∈ fiber π j, h i * D.t (π i) l = 0
      calc
        _ = ∑ i ∈ fiber π j, h i * D.t j l := sum_congr rfl fun i hi => by
          rw [(mem_filter.mp hi).2]
        _ = 0 := by rw [← sum_mul,hp,zero_mul]
    calc
      _ = ∑ i ∈ O, h i * ((if i = l then 1 else 0) - D.t (π i) l) :=
        sum_congr rfl fun i hi => by rw [map_smul,Pi.smul_apply,D.acts i hi];rfl
      _ = ∑ i, h i * ((if i = l then 1 else 0) - D.t (π i) l) :=
        sum_subset (subset_univ _) fun i _ hi => by rw [hz i hi,zero_mul]
      _ = h l := by simp [mul_sub,sum_sub_distrib,ht]
  intro e
  rw [sum_apply,traffic,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _)

omit [Fintype J] in
theorem load_part {q : J → ℝ} (ha : ∀ e j, ∑ i ∈ fiber π j, A e i = q j)
    (w : E → ℝ) (j : J) :
    ∑ i ∈ fiber π j, loads A w i = (∑ e, w e) * q j := by
  simp only [load_eq]
  rw [sum_comm,sum_mul]
  exact sum_congr rfl fun e _ => by rw [← mul_sum,ha]

/-- The size of the correction can use a separate bound on the total excess. -/
theorem correct_mass (D : Transfers A π O) {q : J → ℝ} {r δ a C M : ℝ}
    (ha : ∀ e j, ∑ i ∈ fiber π j, A e i = q j)
    (hs : ∀ j, ((fiber π j).card:ℝ) = r*q j)
    (w v : E → ℝ) (hv : ∑ e, v e = 1)
    (hl : ∀ i, |loads A v i| ≤ a) (hv₀ : ∀ i ∉ O, loads A v i = 0)
    (hw : ∀ i, |loads A w i - 1| ≤ δ) (hw₀ : ∀ i ∉ O, loads A w i = 1)
    (cost : |(∑ e, w e) - r| ≤ M)
    (floor : ∀ e, M*|v e| + (δ+M*a)*D.traffic e ≤ w e)
    (cap : ∀ e, 2*w e ≤ C) :
    ∃ u ∈ box E C, loads A u = 1 := by
  let k := (∑ e, w e) - r
  have hk : |k| ≤ M := cost
  let h := fun i => loads A w i - 1 - k * loads A v i
  have hz (i) (hi : i ∉ O) : h i = 0 := by simp [h,hw₀ i hi,hv₀ i hi]
  have hp (j) : ∑ i ∈ fiber π j, h i = 0 := by
    unfold h
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,load_part ha,load_part ha,
      hv,sum_const,nsmul_eq_mul,hs]
    unfold k;ring
  have hb (i) : |h i| ≤ δ + M*a := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (hw i) (mul_le_mul hk (hl i) (abs_nonneg _) ((abs_nonneg _).trans hk))
  obtain ⟨b,hb₁,hb₂⟩ := D.route hz hp hb
  let u := fun e => w e - (k * v e + b e)
  have hu (e) : |k*v e+b e| ≤ w e := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_right hk (abs_nonneg _)) (hb₂ e)).trans (floor e)
  refine ⟨u,⟨fun e => sub_nonneg.mpr (abs_le.mp (hu e)).2,?_⟩,?_⟩
  · intro e
    change w e - (k*v e+b e) ≤ C
    linarith only [cap e,(abs_le.mp (hu e)).1]
  change loads A (w - (k • v + b)) = 1
  rw [map_sub,map_add,map_smul,hb₁]
  ext i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h,Pi.one_apply]
  ring

end RandomTree.Fractional
