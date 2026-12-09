import Graceful.BeforeCorrection
import Graceful.EndLoss

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

open Prune Prune.Periodic
variable {x : Index m → Hue} {δ ρ : ℝ}
    {n : ℕ} {G : SimpleGraph (Fin (m+1))} {z : Fin (m+1)} {H : Start G z}
    {Q : Finset (Fin (m+1))} {W : Prefix H Q n} {C : Core G z}

def over (K : ℕ) (D : Finset ℕ) :=
  (D.filter (fun d => m-K < d)).image (Slot.diff (N:=m+1))

theorem trimmed (C : Core G z) (x : Index m → Hue) (K : ℕ) :
    C.resources \ (over (m:=m) K C.D ∪ excessSet C x) =
    triple C.A (C.P ∩ originalP x) (C.D ∩ Icc 1 (m-K)) := by
  ext i
  cases i with
  | parent _ => simp [Core.resources,over,excessSet,triple]
  | pos a =>
    simp [Core.resources,over,excessSet,triple,originalP]
    tauto
  | diff d =>
    have hh : d ∈ C.D → 1 ≤ d := fun h => (mem_Icc.mp (mem_sdiff.mp h).1).1
    by_cases hu : d ∈ C.D
    · simp [Core.resources,over,excessSet,triple,hu,hh hu]
    simp [Core.resources,over,excessSet,triple,hu]

theorem corrections_of_error (hq : 0 < q) (hk : K ≤ m) (hm : 128*n+100 ≤ m+1)
    (ht : Targets p δ n (over (m:=m) K C.D))
    (hh : EndsKept W (over (m:=m) K C.D) C.resources x)
    (hu : 4*((over (m:=m) K C.D).card:ℝ) ≤ tol q*K/2)
    (hv : 4*((excessSet C x).card:ℝ) ≤ tol q*m/20)
    (he : Error K (tol q/2) C.A (C.P ∩ originalP x) (C.D ∩ Icc 1 (m-K)) x) :
    Corrections W C.resources (over (m:=m) K C.D) (excessSet C x) p x q δ K := by
  refine ⟨hm,union_subset ?_ ?_,ht,?_,hh,hu,hv,?_⟩
  · exact (image_subset_image (filter_subset _ _)).trans
      (subset_union_right.trans subset_union_right)
  · exact (image_subset_image (filter_subset _ _)).trans
      (subset_union_left.trans subset_union_right)
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact ⟨a,rfl,(mem_filter.mp ha).2⟩
  rw [trimmed]
  exact he.close (half_pos (tol_pos hq)) hk (C.disjoint.mono_right inter_subset_left)
    inter_subset_right

end RandomTree.Supply
