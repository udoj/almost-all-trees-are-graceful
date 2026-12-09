import Graceful.WeightedObjectives

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

open Prune Rounding Restricted
variable {k s b t d n j : ℕ} {G : SimpleGraph (Fin (m+1))} {z : Fin (m+1)}
    {Λ : Layout G z k r s b K t} {W : FixedPart Λ n} {x : Index m → Hue} {δ u : ℝ}
    {E J : Type} [Fintype E] [Fintype J] {C : Catalogue Λ E} {F : First C p d J}
    {B : Finset E} {M : Matched Λ d x}

variable (g : Chosen W F B M)
include g

theorem Chosen.vertices_eq : M.A = W.initial.X.A ∪ B.biUnion (fun e => (C.X e).A) :=
  g.glued.vertices

theorem Chosen.differences_eq :
    lengths G M.A M.f = W.initial.X.dif ∪ B.biUnion (fun e => (C.X e).dif) :=
  g.glued.differences

theorem Chosen.position_colour {e : E} (he : e ∈ B) {v : Label m} (hv : v ∈ (C.X e).A) :
    x (false,M.f v) = C.want e (.inr (false,(C.X e).f v)) := by
  have hh : M.f v = (C.X e).f v := g.glued.right e he hv
  rw [hh]
  exact g.accepts e he _ (C.positions e _ (mem_image_of_mem _ hv)).1

theorem Chosen.protected_pos (a : Label m) (ha : a ∈ originalP x)
    (hu : a ∈ M.A.image M.f) : a ∈ W.initial.X.pos := by
  have hh : M.A.image M.f = W.initial.X.pos ∪ B.biUnion (fun e => (C.X e).pos) :=
    g.glued.positions
  rw [hh] at hu
  rcases mem_union.mp hu with h|h
  · exact h
  obtain ⟨e,he,hi⟩ := mem_biUnion.mp h
  obtain ⟨h1,h2⟩ := C.positions e _ hi
  exact (h2 ((g.accepts e he _ h1).symm.trans (mem_filter.mp ha).2)).elim

theorem Chosen.disjoint_lengths :
    (↑B : Set E).PairwiseDisjoint fun e => (C.X e).dif :=
  fun e he f hf hn => (C.apart (g.matching e he f hf hn)).differences

theorem Chosen.window_le (S : Finset ℕ) :
    ∑ e ∈ B, hitsIn C S e ≤ ((S ∩ lengths G M.A M.f).card:ℝ) := by
  have hd : (↑B : Set E).PairwiseDisjoint (fun e => S ∩ (C.X e).dif) :=
    fun _ he _ hf hn => (g.disjoint_lengths he hf hn).mono
      inter_subset_right inter_subset_right
  have hs : B.biUnion (fun e => S ∩ (C.X e).dif) ⊆ S ∩ lengths G M.A M.f := by
    intro a ha
    obtain ⟨e,he,hv⟩ := mem_biUnion.mp ha
    obtain ⟨hs,hd⟩ := mem_inter.mp hv
    rw [g.differences_eq]
    exact mem_inter.mpr ⟨hs,mem_union_right _ (mem_biUnion.mpr ⟨e,he,hd⟩)⟩
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)
  rw [card_biUnion hd,Nat.cast_sum] at hh
  exact hh

theorem Chosen.parent_hits (h : Weighted W F q δ u j) :
    ∑ e ∈ B, (((C.X e).A ∩ Λ.sites.parents).card:ℝ) ≤
      ((originalA x ∩ M.A.image M.f).card:ℝ) := by
  let S := fun e => (C.X e).A ∩ Λ.sites.parents
  have hd : (↑B : Set E).PairwiseDisjoint S := fun e he f hf hn =>
    (C.apart (g.matching e he f hf hn)).vertices.mono inter_subset_left inter_subset_left
  have hv : B.biUnion S ⊆ M.A := by
    rw [g.vertices_eq]
    exact (biUnion_mono fun _ _ => inter_subset_left).trans subset_union_right
  have hs : (B.biUnion S).image M.f ⊆ originalA x ∩ M.A.image M.f := by
    intro a ha
    obtain ⟨v,hv',rfl⟩ := mem_image.mp ha
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_image_of_mem _ (hv hv')⟩
    obtain ⟨e,he,hvp⟩ := mem_biUnion.mp hv'
    obtain ⟨ha',hp⟩ := mem_inter.mp hvp
    exact (g.position_colour he ha').trans ((h.typeAt e v ha').mpr hp)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)
  rw [card_image_of_injOn (M.valid.inj.mono hv),card_biUnion hd,Nat.cast_sum] at hh
  exact hh

end RandomTree.Supply
