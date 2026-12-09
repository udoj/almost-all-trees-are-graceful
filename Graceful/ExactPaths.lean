import Graceful.ReserveCost

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

variable {γ a σ μ : ℝ} {x : Index m → Hue}

theorem exact_paths (z : Size m K q ξ p) (hk : 20*K ≤ m) (hK : K = cutoff (m+1) ξ)
    (ha : Reserve.Share q γ a) (hb : a < tol q*ξ/10^6) (hs : Reserve.Scale p q γ a ξ μ σ)
    (hl : Reserve.Large q σ 0 (m+1)) (hy : Reserve.Good p q σ x)
    (hf : UniformCompletion q ξ (σ/100) x)
    (hu : Close K (tol q) U x) (hr : ∀ i, profile U i = quota r i)
    (hc : U.card ≤ m+1) (hg : ∀ i, γ*((m+1:ℕ):ℝ) ≤ (profile (Reserve.ordinarySlots U) i:ℝ)) :
    Tiled (bag U) := by
  have h := reserve_data z hk hu hc hg
  obtain ⟨u,hu',hδ,_,he,_⟩ := h.setup ha hs hl (j:=0) (by omega) (fun _ => ∅)
  have hn := Nat.succ_pos m
  obtain ⟨Q,R,ht,hq⟩ := u.choose hn hy
  obtain ⟨X,hx⟩ := (hy.1 hn).install ht.2.2.1 ht.limits.1
  have hxs : X ⊆ U := fun i hi => u.edits.known hn i (hx.fresh i hi).1
    (fun e => (hx.fresh i hi).2 (mem_union_left _ e))
  have hsub := union_subset hxs ht.sub
  let V := Reserve.outside U X R Q
  have hmeas := ht.2.2.2.1
  rw [hu',hδ] at hmeas
  have hd := reserve_cost z ha.pos hb hs.size hmeas hc hx.count
  have hv := hu.remove z.positive (by omega) hsub hd
  have hbal := hx.balance ht.2.2.1 hr hsub
  have hpk : Covered V (finalCap q (accuracy q) ξ) (σ/100) := by
    unfold UniformCompletion at hf
    rw [← hK] at hf
    exact hf V hv _ hbal
  have hp : Placement.Supply Q V u.l u.ε := by
    refine ⟨?_,hq.2⟩
    intro B hb' hB i hi
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    exact hq.1 B hb' hB i (mem_sdiff.mpr ⟨hi,fun e =>
      hi' (mem_union_right _ (mem_union_right _ e))⟩)
  have hsum : bag V + bag (X ∪ (R ∪ Q)) = bag U := sum_sdiff hsub
  rw [← hsum,hx.equation ht.2.2.1]
  rw [← he] at hpk
  exact finish_tiling hpk u.room hx.ready hp

end RandomTree.Supply
