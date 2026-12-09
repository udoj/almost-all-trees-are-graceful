import Graceful.FillCore

/-! Gluing partial labellings whose vertex sets are separated and
whose numerical resources are disjoint. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function Placement Colour
open scoped Classical
variable {N : ℕ} {G : SimpleGraph (Fin N)}

structure Piece (G : SimpleGraph (Fin N)) where
  A : Finset (Fin N)
  f : Fin N → Fin N
  valid : Valid G A f

namespace Piece
def pos (X : Piece G) := X.A.image X.f
def dif (X : Piece G) := lengths G X.A X.f

structure Apart (X Y : Piece G) : Prop where
  vertices : Disjoint X.A Y.A
  edges : ∀ i ∈ X.A, ∀ j ∈ Y.A, ¬G.Adj i j
  positions : Disjoint X.pos Y.pos
  differences : Disjoint X.dif Y.dif

structure Joins (X Y Z : Piece G) : Prop where
  vertices : Z.A = X.A ∪ Y.A
  left : Set.EqOn Z.f X.f ↑X.A
  right : Set.EqOn Z.f Y.f ↑Y.A
  positions : Z.pos = X.pos ∪ Y.pos
  differences : Z.dif = X.dif ∪ Y.dif

variable {X Y Z T : Piece G}
theorem Apart.edge_union (h : Apart X Y) :
    internal G (X.A ∪ Y.A) = internal G X.A ∪ internal G Y.A := by
  apply Subset.antisymm _ (union_subset (internal_mono G subset_union_left)
    (internal_mono G subset_union_right))
  intro e he
  induction e using Sym2.inductionOn with
  | _ i j =>
    obtain ⟨hm,hv⟩ := mem_inter.mp he
    have ha := G.mem_edgeSet.mp (mem_edgeFinset.mp hm)
    obtain ⟨hi,hj⟩ := mk_mem_sym2_iff.mp hv
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact mem_union_left _ (mem_inter.mpr ⟨hm,mk_mem_sym2_iff.mpr ⟨hi,hj⟩⟩)
    · exact (h.edges i hi j hj ha).elim
    · exact (h.edges j hj i hi ha.symm).elim
    exact mem_union_right _ (mem_inter.mpr ⟨hm,mk_mem_sym2_iff.mpr ⟨hi,hj⟩⟩)

theorem inject_pair {α β : Type} [DecidableEq α] [DecidableEq β] {A B : Finset α}
    {f g u : α → β} (hf : Set.InjOn f ↑A) (hg : Set.InjOn g ↑B)
    (hl : Set.EqOn u f ↑A) (hr : Set.EqOn u g ↑B)
    (hd : Disjoint (A.image f) (B.image g)) : Set.InjOn u ↑(A ∪ B) := by
  have sep (i) (hi : i ∈ A) (j) (hj : j ∈ B) (he : u i = u j) : False :=
    disjoint_left.mp hd (mem_image_of_mem _ hi)
      (mem_image.mpr ⟨j,hj,(hr hj).symm.trans (he.symm.trans (hl hi))⟩)
  intro i hi j hj he
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact hf hi hj ((hl hi).symm.trans (he.trans (hl hj)))
  · exact (sep i hi j hj he).elim
  · exact (sep j hj i hi he.symm).elim
  exact hg hi hj ((hr hi).symm.trans (he.trans (hr hj)))

theorem Apart.join (h : Apart X Y) : ∃ Z, Joins X Y Z := by
  let f := fun v => if v ∈ X.A then X.f v else Y.f v
  have hl : Set.EqOn f X.f ↑X.A := fun _ hi => if_pos hi
  have hr : Set.EqOn f Y.f ↑Y.A := fun _ hi => if_neg (disjoint_right.mp h.vertices hi)
  have hm := same_length G hl
  have hn := same_length G hr
  have hv : Valid G (X.A ∪ Y.A) f := by
    refine ⟨inject_pair X.valid.inj Y.valid.inj hl hr h.positions,?_⟩
    rw [h.edge_union]
    exact inject_pair X.valid.diff Y.valid.diff hm hn h.differences
  refine ⟨⟨_,_,hv⟩,rfl,hl,hr,?_,?_⟩
  · change (X.A ∪ Y.A).image f = _
    rw [image_union,image_congr hl,image_congr hr];rfl
  change (internal G (X.A ∪ Y.A)).image (partialLength f) = _
  rw [h.edge_union,image_union,image_congr hm,image_congr hn];rfl

end Piece
end RandomTree.Prune
