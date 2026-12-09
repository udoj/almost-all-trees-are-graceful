import Graceful.PolyaIdentities

/-! The effect of increasing nonnegative weights at a finite cutoff is
bounded by the difference of the unrestricted multiset products. -/
noncomputable section
namespace RandomTree.Shapes
open Finset
open scoped Classical
variable {T : Type}

theorem multW_mono {v w : T → ℝ} (hv : ∀ x, 0 ≤ v x) (hle : ∀ x, v x ≤ w x)
    (m : Multiset T) : multW v m ≤ multW w m := by
  induction m using Multiset.induction_on with
  | empty => simp [multW]
  | @cons x m ih =>
    simp only [multW,Multiset.map_cons,Multiset.prod_cons]
    exact mul_le_mul (hle x) ih (multW_nonneg hv m) ((hv x).trans (hle x))

theorem multW_gap {w v : T → ℝ} (hv : ∀ x, 0 ≤ v x) (hle : ∀ x, v x ≤ w x)
    (hu : ∀ x, w x < 1) (A : Finset T) (B : Finset (Multiset T))
    (hB : ∀ m ∈ B, ∀ x ∈ m, x ∈ A) :
    (∑ m ∈ B, multW w m) - (∑ m ∈ B, multW v m) ≤
      (∏ x ∈ A, (1-w x)⁻¹) - (∏ x ∈ A, (1-v x)⁻¹) := by
  have hg := (multW_hasSum (fun x => (hv x).trans (hle x)) hu A).sub
    (multW_hasSum hv (fun x => (hle x).trans_lt (hu x)) A)
  rw [← hg.tsum_eq, ← sum_sub_distrib]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (hg.summable.sum_le_tsum B ?_)
  · intro m hm
    simp only [Pi.sub_apply, if_pos (hB m hm)]
  intro m _
  split
  · exact sub_nonneg.mpr (multW_mono hv hle m)
  simp

namespace Species
variable (S : Species T)
theorem box_gap {w v : T → ℝ} (hv : ∀ x, 0 ≤ v x) (hle : ∀ x, v x ≤ w x)
    (hu : ∀ x, w x < 1) (n : ℕ) :
    (∑ x ∈ S.box (n+1), multW w (S.kids x)) - (∑ x ∈ S.box (n+1), multW v (S.kids x)) ≤
      (∏ x ∈ S.box n, (1-w x)⁻¹) - (∏ x ∈ S.box n, (1-v x)⁻¹) := by
  have h : ∀ m ∈ (S.box (n+1)).image S.kids, ∀ x ∈ m, x ∈ S.box n := by
    intro m hm x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
    exact S.mem_box.mpr (Nat.le_of_lt_succ ((S.smaller hx).trans_le (S.mem_box.mp hy)))
  have hh := multW_gap hv hle hu (S.box n) _ h
  rw [sum_image (fun _ _ _ _ he => S.kids.injective he),
    sum_image (fun _ _ _ _ he => S.kids.injective he)] at hh
  exact hh

end Species
end RandomTree.Shapes
