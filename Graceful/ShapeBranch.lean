import Graceful.ShapeSpecies
noncomputable section
namespace RandomTree.Shapes
open Finset Filter SimpleGraph Prune
open scoped Classical Topology
variable {T : Type} {N : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N}
def children (R : Rooted G z) (v : Fin N) : Finset (Fin N) :=
  univ.filter fun w => w ≠ z ∧ R.p w = v
namespace Species
variable (S : Species T)
def Coding (R : Rooted G z) (f : Fin N → T) : Prop :=
  ∀ v, S.kids (f v) = (children R v).val.map f
def Represents (G : SimpleGraph (Fin N)) (z : Fin N) (x : T) : Prop :=
  ∃ (R : Rooted G z) (f : Fin N → T), S.Coding R f ∧ f z = x
end Species
end RandomTree.Shapes
