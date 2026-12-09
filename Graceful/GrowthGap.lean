import Graceful.PolyaIdentities

/-! A one-sided quadratic estimate at the critical radius.
No assumption about differentiability at that radius is required. -/
noncomputable section
namespace RandomTree.Shapes.Species
open Finset Filter
open scoped Classical Topology

variable {T : Type} (S : Species T) {r z : ℝ}

theorem below_box (hr : 0 < r) (hr' : r < 1)
    (hs : Summable (fun x : T => r ^ S.size x))
    (hz : 0 < z) (hzr : z < r) (n : ℕ) :
    r * (∑ x ∈ S.box (n+1), z ^ S.size x) *
      ((∑ x ∈ S.box n, r ^ S.size x) - (∑ x ∈ S.box n, z ^ S.size x) + 1)
      ≤ z * (∑' x : T, r ^ S.size x) := by
  let w := fun x : T => z ^ S.size x
  let v := fun x : T => r ^ S.size x
  let R := ∑' x, v x
  let D := (∑ x ∈ S.box n, v x) - (∑ x ∈ S.box n, w x)
  have hw : ∀ x, 0 ≤ w x := fun x => pow_nonneg hz.le _
  have hv : ∀ x, v x < 1 := fun x => pow_lt_one₀ hr.le hr' (S.pos x).ne'
  have hle : ∀ x, w x ≤ v x := fun x => pow_le_pow_left₀ hz.le hzr.le _
  have hw' : ∀ x, w x < 1 := fun x => (hle x).trans_lt (hv x)
  have hb : (∑ x ∈ S.box n, (w x-v x)/(1-w x)) ≤ -D := by
    unfold D
    rw [neg_sub,← sum_sub_distrib]
    refine sum_le_sum ?_
    intro x _
    rw [div_le_iff₀ (sub_pos.mpr (hw' x))]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hle x)) (hw x)]
  have ha : r * (∑ x ∈ S.box (n+1), multW w (S.kids x)) ≤ R * Real.exp (-D) := by
    apply (mul_le_mul_of_nonneg_left
      ((S.box_upper hw hw' n).trans (product_ratio hw' hv (S.box n))) hr.le).trans
    rw [← mul_assoc]
    exact mul_le_mul (S.box_lower hr hr' hs n) (Real.exp_le_exp.mpr hb)
      (Real.exp_pos _).le (tsum_nonneg fun x => pow_nonneg hr.le _)
  have hi : r * (∑ x ∈ S.box (n+1), w x) ≤ z * R * Real.exp (-D) := by
    rw [mul_assoc z]
    have he : (∑ x ∈ S.box (n+1), w x) =
        z * ∑ x ∈ S.box (n+1), multW w (S.kids x) := by
      rw [mul_sum]
      exact sum_congr rfl (fun x _ => S.root_weight z x)
    rw [he,mul_left_comm r]
    exact mul_le_mul_of_nonneg_left ha hz.le
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at hi
  exact (mul_le_mul_of_nonneg_left (Real.add_one_le_exp D)
    (mul_nonneg hr.le (sum_nonneg fun i _ => hw i))).trans hi

theorem gap (hr : 0 < r) (hr' : r ≤ 1/2)
    (hs : Summable (fun x : T => r ^ S.size x))
    (hm : (∑' x : T, r ^ S.size x) ≤ 1) (hz : 0 < z) (hzr : z < r) :
    r-z ≤ (1 - ∑' x : T, z ^ S.size x)^2 := by
  let R := ∑' x, r ^ S.size x
  let Z := ∑' x, z ^ S.size x
  have hle : ∀ x, z ^ S.size x ≤ r ^ S.size x := fun _ => pow_le_pow_left₀ hz.le hzr.le _
  have hs' := hs.of_nonneg_of_le (fun _ => pow_nonneg hz.le _) hle
  have h₁ : R ≤ 1 := hm
  have h₂ : r ≤ R := by
    simpa [S.root_size] using hs.le_tsum (S.root 0) (fun _ _ => pow_nonneg hr.le _)
  have h₃ : Z ≤ R := hs'.tsum_le_tsum hle hs
  have hR : Tendsto (fun n => ∑ x ∈ S.box n, r ^ S.size x) atTop (𝓝 R) :=
    hs.hasSum.comp S.box_cofinal
  have hZ : Tendsto (fun n => ∑ x ∈ S.box n, z ^ S.size x) atTop (𝓝 Z) :=
    hs'.hasSum.comp S.box_cofinal
  have he : r * Z * (R-Z+1) ≤ z * R :=
    le_of_tendsto (((hZ.comp (tendsto_add_atTop_nat 1)).const_mul r).mul
      ((hR.sub hZ).add_const 1)) (Eventually.of_forall
        (S.below_box hr (by linarith only [hr']) hs hz hzr))
  have h₄ : (r-z)*R ≤ (R-Z)*(1-Z)*r := by linarith only [he]
  apply le_of_mul_le_mul_right _ hr
  change (r-z)*r ≤ (1-Z)^2*r
  apply (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hzr.le)).trans
  apply h₄.trans
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_right h₁ _) (sub_nonneg.mpr (h₃.trans h₁))) hr.le

end RandomTree.Shapes.Species
