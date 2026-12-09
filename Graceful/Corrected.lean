import Graceful.AfterEdits

/-! The paths used to remove exceptional differences and positions
must also be counted in the tiling of the original demand. -/
noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Slot SimpleGraph Colour
open scoped Classical
variable {N r : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N} {L : Core G z}
    {y : Draw N → Hue} {p : Law Hue} {w : Triple N → ℝ} {q β η : ℝ}

def outside (S X R Q : Finset (Slot N)) := S \ (X ∪ (R ∪ Q))

end RandomTree.Reserve
