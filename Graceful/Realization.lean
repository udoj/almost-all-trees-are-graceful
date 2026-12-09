import Graceful.FreeLabels
import Graceful.FromColour

/-! From weighted placements to an actual partial labelling of the tree.
All simultaneous objectives of the first matching remain available. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function Placement Colour Rounding Restricted Real
open scoped Classical
variable {N K k r s b t d : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N}
    {y : Draw N → Hue} {L : Layout G z k r s b K t} {E J : Type} {p : Law Hue}
    {C : Catalogue L E}

theorem Layout.active_sub (L : Layout G z k r s b K t) : L.active ⊆ L.region := by
  apply union_subset_union Subset.rfl
  intro i hi
  obtain ⟨j,hj,hh⟩ := in_zone.mp hi
  exact in_zone.mpr ⟨j,mem_union_right _ hj,hh⟩

structure Initial (C : Catalogue L E) where
  X : Piece G
  marked : L.first.A ⊆ X.A
  agrees : Set.EqOn X.f L.first.f ↑L.first.A
  inside : X.A ⊆ L.cut.C
  active : X.A ⊆ L.active
  other : ∀ e, (C.X e).A ⊆ L.active
  apart : ∀ e, X.Apart (C.X e)
  extreme : Disjoint X.pos (middle N)
  high : ∀ m ∈ X.dif, 3*N < 4*m

def Initial.seed (I : Initial C) (M : Finset E) (y : Draw N → Hue) : Seed C M y where
  part := I.X
  inside := I.inside
  region := I.active.trans L.active_sub
  start := I.marked
  agrees := I.agrees
  away e _ := I.apart e
  positions := I.extreme.mono_right (filter_subset _ _)
  differences := by
    apply disjoint_left.mpr
    intro m hm h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact not_le_of_gt (I.high _ hm) (mem_filter.mp hi).2.2.1

variable [Fintype E] [Fintype J]

variable {I : Initial C} {F : First C p d J}

end RandomTree.Prune
