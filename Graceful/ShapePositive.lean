import Graceful.ShapeCounting

/-! Positive formulation for unrooted isomorphism classes. Both the
vertex labelling and the map on edges are required to be bijective. -/
noncomputable section
namespace RandomTree.Shapes
open Finset SimpleGraph Filter
open scoped Classical Topology

variable {n : ℕ} {G H : SimpleGraph (Fin n)}

/-- The permutation witnessing gracefulness may depend on the chosen vertex. -/
def good (G : SimpleGraph (Fin n)) : Prop :=
  ∀ z, ∃ f : Equiv.Perm (Fin n), (f z).val = 0 ∧
    Set.BijOn (lengthOf f) ↑G.edgeFinset (Set.Icc 1 (n-1))

theorem good_iff (ht : G.IsTree) : good G ↔ AllZeros G := by
  refine ⟨?_,edge_bijection ht⟩
  intro h z
  obtain ⟨f,hf,he⟩ := h z
  refine ⟨f,hf,Finset.coe_injective ?_⟩
  rw [coe_image,coe_Icc]
  exact he.image_eq

theorem good_pull (e : G ≃g H) (h : good H) : good G := by
  intro z
  obtain ⟨f,hf,he⟩ := h (e z)
  refine ⟨e.toEquiv.trans f,hf,?_⟩
  have hm : Set.BijOn (Sym2.map e) ↑G.edgeFinset ↑H.edgeFinset := by
    rw [G.coe_edgeFinset,H.coe_edgeFinset]
    refine ⟨fun _ h => e.map_mem_edgeSet_iff.mpr h,(Sym2.map.injective e.injective).injOn,?_⟩
    intro y hy
    obtain ⟨x,hx⟩ := e.mapEdgeSet.surjective ⟨y,hy⟩
    exact ⟨x.val,x.property,congrArg Subtype.val hx⟩
  have hc : lengthOf (e.toEquiv.trans f) = lengthOf f ∘ Sym2.map e := by
    funext a
    induction a using Sym2.inductionOn with
    | _ i j => rfl
  rw [hc]
  exact he.comp hm

theorem good_iso (e : G ≃g H) : good G ↔ good H :=
  ⟨good_pull e.symm, good_pull e⟩

def goodShapes (n : ℕ) : Finset (Shape n) :=
  ((allTrees n).filter good).image shape

theorem mem_goodShapes (ht : G.IsTree) : shape G ∈ goodShapes n ↔ good G := by
  constructor
  · intro h
    obtain ⟨H,hh,he⟩ := mem_image.mp h
    obtain ⟨e⟩ := shape_eq.mp he
    exact (good_iso e).mp (mem_filter.mp hh).2
  intro h
  exact mem_image.mpr ⟨G,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,h⟩,rfl⟩

theorem partition (n : ℕ) :
    (goodShapes n).card + (badShapes n).card = (allShapes n).card := by
  have hd : Disjoint (goodShapes n) (badShapes n) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨G,hG,rfl⟩ := mem_image.mp hy
    obtain ⟨hm,hn⟩ := mem_filter.mp hG
    have ht : G.IsTree := (mem_filter.mp hm).2
    exact hn ((good_iff ht).mp ((mem_goodShapes ht).mp hx))
  rw [←card_union_of_disjoint hd]
  apply congrArg Finset.card
  apply Subset.antisymm (union_subset (image_subset_image (filter_subset _ _))
    (image_subset_image (filter_subset _ _)))
  intro q hq
  obtain ⟨G,hG,rfl⟩ := mem_image.mp hq
  have ht : G.IsTree := (mem_filter.mp hG).2
  by_cases h : AllZeros G
  · exact mem_union_left _ ((mem_goodShapes ht).mpr ((good_iff ht).mpr h))
  exact mem_union_right _ (mem_image.mpr ⟨G,mem_filter.mpr ⟨hG,h⟩,rfl⟩)

end RandomTree.Shapes
