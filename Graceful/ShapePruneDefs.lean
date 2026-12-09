import Graceful.ShapeBranch

/-! Marked obstructions and the local configuration used to start the labelling. -/
noncomputable section
namespace RandomTree.Shapes.Species
open SimpleGraph Prune
open scoped Classical
variable {T : Type} (S : Species T)

/-- The root of some representative cannot receive zero. -/
def Bad (x : T) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (z : Fin n),
    G.IsTree ∧ S.Represents G z x ∧ ¬ CoversFrom G z n

/-- A marked obstruction at which the initial configuration is available. -/
def Block (x : T) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (z : Fin n),
    G.IsTree ∧ S.Represents G z x ∧ Fork G z ∧ ¬ CoversFrom G z n

end RandomTree.Shapes.Species
