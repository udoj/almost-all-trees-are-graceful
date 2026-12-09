import Graceful.PathFamily

noncomputable section
namespace RandomTree.Placement
open Finset Slot
open scoped Classical
variable {N r l : ℕ} {U F : Finset (Slot N)} {P : Bag N} {C ε : ℝ}

def covered (U : Finset (Slot N)) (M : Finset ↥(paths U)) :=
  M.biUnion fun z => slots z.val

theorem packed {M : Finset ↥(paths U)} (h : Rounding.Matching (block U) M) :
    covered U M ⊆ U ∧ Tiled (bag (covered U M)) ∧ (covered U M).card = 5*M.card := by
  have hd : (↑M : Set ↥(paths U)).PairwiseDisjoint (fun z => slots z.val) := by
    intro z hz y hy hn
    apply disjoint_left.mpr
    intro i hi hj
    let u : ↥U := ⟨i,(legal z).1 hi⟩
    have hu : u ∈ block U z := mem_filter.mpr ⟨mem_univ _,hi⟩
    have hv : u ∈ block U y := mem_filter.mpr ⟨mem_univ _,hj⟩
    exact disjoint_left.mp (h z hz y hy hn) hu hv
  unfold covered
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨z,_,h'⟩ := mem_biUnion.mp hi
    exact (legal z).1 h'
  · rw [bag,sum_biUnion hd]
    exact Tiled.sum (t:=fun z : ↥(paths U) => bag (slots z.val)) (fun z _ => tiled_path z)
  rw [card_biUnion hd,sum_const_nat (fun z _ => path_size z)]
  exact Nat.mul_comm _ _

theorem remaining_balance {B : Finset (Slot N)} (hu : ∀ j, profile U j = quota r j)
    (hs : B ⊆ U) (hb : Tiled (bag B)) :
    ∀ j, profile (U \ B) j = quota (profile (U \ B) 0) j := by
  obtain ⟨u,h⟩ := hb.shape U (by
    intro i hi
    rw [bag_apply] at hi
    split at hi
    next hx => exact hs hx
    omega)
  have hh (j : Fin 3) : profile (U \ B) j + quota u j = quota r j := by
    have he : bag (U \ B) + bag B = bag U := sum_sdiff hs
    have ha : (∑ i ∈ group U j, (bag (U \ B) + bag B) i) = quota r j := by
      rw [he,profile_bag (Subset.refl U),hu]
    simp only [Pi.add_apply,sum_add_distrib,profile_bag (sdiff_subset : U \ B ⊆ U),h] at ha
    exact ha
  intro j
  have h0 := hh 0
  have hj := hh j
  simp only [quota,if_true] at h0 hj ⊢
  split_ifs at * <;> omega

def Supply (F U : Finset (Slot N)) (l : ℕ) (ε : ℝ) :=
  (∀ B ⊆ F, (B.card:ℝ) < 44*ε*N → ∀ s ∈ U,
    ∃ Z ⊆ F \ B, Z.card = 4 ∧ Tiled (unitSlot s + bag Z)) ∧
  (∀ B ⊆ F, B.card < 5*l → ∃ Z ⊆ F \ B, Z.card = 5 ∧ Tiled (bag Z))

end RandomTree.Placement
