import Graceful.StartMatching
import Graceful.Corrected
import Graceful.EarlyPaths
import Graceful.AfterEdits

/-! On the realised tree, neither the matching, the assignment to free
parents, nor the subsequent greedy extension can spend a protected end. -/
noncomputable section
namespace RandomTree.Prune
open Finset Function SimpleGraph Placement Colour Slot Periodic
open scoped Classical
variable {N n k K r s b t d : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N}
    {L : Layout G z k r s b K t} {E J : Type} {C : Catalogue L E}
    [Fintype E] [Fintype J] {p : Law Hue} {F : First C p d J} {y : Draw N → Hue}
    {I : Initial C} {ξ : ℝ} {D : Finset (Slot N)}

def excessSet (A : Core G z) (y : Draw N → Hue) :=
  (A.P.filter (fun x => y (false,x) ≠ 1)).image Slot.pos

end RandomTree.Prune
