import Graceful.Protected

/-! A global estimate on the losses of interior resources suffices.
Outside the middle half only the initial placements can have used a
position of the protected colour. -/
noncomputable section
namespace RandomTree.Prune
open Finset Function SimpleGraph Placement Colour Slot Periodic Reserve
open scoped Classical
variable {N n k K r s b t d : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N}
    {L : Layout G z k r s b K t} {E J : Type} {C : Catalogue L E}
    [Fintype E] [Fintype J] {p : Law Hue} {F : First C p d J} {y : Draw N → Hue}
    {I : Initial C} {q ξ : ℝ} {D : Finset (Slot N)}

theorem Prefix.position_bound {H : Start G z} {Q : Finset (Fin N)} (A : Prefix H Q n) :
    A.X.pos.card ≤ 5+56*n := by
  obtain ⟨u,hu⟩ := A.positions
  let V := univ.image (fun i : Entry n => value z u (Periodic.hub i))
  let W := univ.image (fun i : Entry n => value z u (endpt i))
  have hv : V.card ≤ n*28 := card_image_le.trans (by simp [Entry,Pendant.Table.Col])
  have hw : W.card ≤ n*28 := card_image_le.trans (by simp [Entry,Pendant.Table.Col])
  have he : H.piece.pos.card ≤ 5 := card_image_le.trans H.count.le
  have ha : A.X.pos ⊆ H.piece.pos ∪ (V ∪ W) := by
    intro x hx
    rcases hu x hx with hi|⟨i,hi|hi⟩
    · exact mem_union_left _ hi
    · exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,hi.symm⟩))
    exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,hi.symm⟩))
  have hc := (card_le_card ha).trans (card_union_le _ _)
  have hh := card_union_le V W
  omega

end RandomTree.Prune
