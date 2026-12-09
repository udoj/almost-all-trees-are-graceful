import Graceful.GreedyBudget

/-! From a sufficiently large partial matching to a labelled core.
The conclusion includes both exact unused counts and the location of
every label and difference spent in this step. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function Placement Colour Filter
open scoped Classical Topology
variable {N K k r s b t d : ℕ} {G : SimpleGraph (Fin N)} {p : Law Hue} {z : Fin N}
    {y : Draw N → Hue} {L : Layout G z k r s b K t}

structure Matched (L : Layout G z k r s b K t) (d : ℕ) (y : Draw N → Hue) where
  A : Finset (Fin N)
  f : Fin N → Fin N
  valid : Valid G A f
  inside : A ⊆ L.cut.C
  start : L.first.A ⊆ A
  agrees : Set.EqOn f L.first.f ↑L.first.A
  wherePlaced : A ⊆ L.first.A ∪ L.forest.A ∪ zone G 2 (L.sites.parents ∪ L.sites.stars)
  missed : L.forest.A.card - A.card ≤ N/d
  positions : Disjoint (openPos y) (A.image f)
  differences : Disjoint (openDiff y) (lengths G A f)

structure Filled (M : Matched L d y) where
  g : Fin N → Fin N
  ext : Extension G M.A L.cut.C M.f g (openPos y) (openDiff y)
  zero : (g z).val = 0
  counts : (L.cut.core g zero).P.card = 2*r ∧ (L.cut.core g zero).D.card = 2*r

end RandomTree.Prune
