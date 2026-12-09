import Graceful.PolyaProduct

/-! Comparison of multiset generating functions by finite products. -/
noncomputable section
namespace RandomTree.Shapes
open Finset Filter
open scoped Classical Topology

variable {T : Type} {w v : T → ℝ}

theorem product_ratio (hw : ∀ x, w x < 1) (hv : ∀ x, v x < 1) (S : Finset T) :
    (∏ x ∈ S, (1-w x)⁻¹) ≤ (∏ x ∈ S, (1-v x)⁻¹) * Real.exp (∑ x ∈ S, (w x - v x)/(1-w x)) := by
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun x _ => inv_nonneg.mpr (sub_nonneg.mpr (hw x).le))
  intro x _
  have ha : 0 < 1 - w x := sub_pos.mpr (hw x)
  have hb : 0 < 1 - v x := sub_pos.mpr (hv x)
  calc
    _ = (1-v x)⁻¹ * ((w x-v x)/(1-w x)+1) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (inv_nonneg.mpr hb.le)

theorem multW_summable (hw : ∀ x, 0 ≤ w x) {a : ℝ} (ha : a < 1)
    (hu : ∀ x, w x ≤ a) (hs : Summable w) : Summable (multW w) := by
  have h' : ∀ x, w x < 1 := fun x => (hu x).trans_lt ha
  have h : 0 < 1-a := sub_pos.mpr ha
  refine summable_of_sum_le (c:=Real.exp ((∑' x, w x)/(1-a))) (multW_nonneg hw) ?_
  intro F
  let S := F.biUnion Multiset.toFinset
  have hm : ∀ m ∈ F, ∀ x ∈ m, x ∈ S :=
    fun m hm x hx => mem_biUnion.mpr ⟨m,hm,Multiset.mem_toFinset.mpr hx⟩
  refine (multW_upper hw h' S F hm).trans ((product_ratio h'
    (v:=fun _ => 0) (fun _ => zero_lt_one) S).trans ?_)
  simp only [sub_zero,inv_one,prod_const_one,one_mul,Real.exp_le_exp]
  calc
    _ ≤ ∑ x ∈ S, w x/(1-a) :=
      sum_le_sum fun x _ => div_le_div_of_nonneg_left (hw x) h (sub_le_sub_left (hu x) 1)
    _ = (∑ x ∈ S, w x)/(1-a) := by simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ _ := div_le_div_of_nonneg_right (hs.sum_le_tsum S fun i _ => hw i) h.le

end RandomTree.Shapes
