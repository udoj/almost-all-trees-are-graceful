import Graceful.Installed
import Graceful.PathPacking

noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Slot
open scoped Classical
variable {N l r : ℕ} {R Q D X S V : Finset (Slot N)} {U : Slot N → Prop}

theorem Sizes.omissions (hs : Sizes R Q l) :
    ∃ B ⊆ Q, ∀ j, profile B j = quota l j := by
  have hh (j) : quota l j ≤ (group Q j).card := by
    have := hs.quota_le j
    unfold profile at this
    omega
  choose b hb hc using fun j => exists_subset_card_eq (hh j)
  refine ⟨univ.biUnion b,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp (hb j hj)).1
  intro j
  have he : group (univ.biUnion b) j = b j := by
    ext i
    constructor
    · intro hi
      obtain ⟨hi,hj⟩ := mem_filter.mp hi
      obtain ⟨k,_,hk⟩ := mem_biUnion.mp hi
      rwa [← hj,(mem_filter.mp (hb k hk)).2]
    intro hi
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_univ _,hi⟩,(mem_filter.mp (hb j hi)).2⟩
  rw [profile,he,hc]

theorem balanced_sdiff (h : ∀ j, profile S j = quota r j)
    (hv : V ⊆ S) (h' : ∀ j, profile V j = quota l j) :
    ∀ j, profile (S \ V) j = quota (profile (S \ V) 0) j := by
  have ht (j : Fin 3) : profile (S \ V) j + quota l j = quota r j := by
    rw [← h',← h]
    have he : group (S \ V) j = group S j \ group V j := by
      ext i;simp only [group,mem_filter,mem_sdiff];tauto
    simp only [profile,he]
    exact card_sdiff_add_card_eq_card (filter_subset_filter _ hv)
  intro j
  have h₀ := ht 0
  have hj := ht j
  simp only [quota,if_true] at h₀ hj ⊢
  split_ifs at * <;> omega

theorem Installed.disjoint (h : Installed U R Q D X l) : Disjoint X (R ∪ Q) :=
  disjoint_left.mpr fun i hi hi' => (h.fresh i hi).2 (mem_union_right _ hi')

theorem Installed.equation (h : Installed U R Q D X l) (hs : Sizes R Q l) :
    bag (X ∪ (R ∪ Q)) = bag X + bag R + bag Q := by
  rw [bag_of_disjoint h.disjoint,bag_of_disjoint hs.disjoint,add_assoc]

theorem Installed.balance (h : Installed U R Q D X l) (hs : Sizes R Q l)
    (hS : ∀ j, profile S j = quota r j) (ha : X ∪ (R ∪ Q) ⊆ S) :
    ∀ j, profile (S \ (X ∪ (R ∪ Q))) j = quota (profile (S \ (X ∪ (R ∪ Q))) 0) j := by
  obtain ⟨B,hb,hc⟩ := hs.omissions
  let W := X ∪ (R ∪ Q)
  have hw : B ⊆ W := hb.trans (subset_union_right.trans subset_union_right)
  have he : bag (W \ B) = bag X + bag R + bag (Q \ B) := by
    have h₁ : bag (W \ B) + bag B = bag W := sum_sdiff hw
    have h₂ : bag (Q \ B) + bag B = bag Q := sum_sdiff hb
    apply add_right_cancel (b:=bag B)
    rw [h₁,add_assoc,h₂]
    exact h.equation hs
  have ht : Tiled (bag (W \ B)) := he.symm ▸ h.ready _ hb hc
  have hh := remaining_balance hS (sdiff_subset.trans ha) ht
  have hi : B ⊆ S \ (W \ B) := by
    intro i hi
    exact mem_sdiff.mpr ⟨ha (hw hi),fun hm => (mem_sdiff.mp hm).2 hi⟩
  have ha' := balanced_sdiff hh hi hc
  have hz : (S \ (W \ B)) \ B = S \ W := by
    ext i;simp only [mem_sdiff];have := @hw i;tauto
  rw [hz] at ha'
  exact ha'

end RandomTree.Reserve
