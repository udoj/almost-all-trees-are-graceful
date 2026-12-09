import Graceful.Separation

noncomputable section
namespace RandomTree.Fractional
open Finset
open scoped Classical
variable {I E J : Type} [Fintype I] [Fintype E] [Fintype J] [DecidableEq J]

def fiber (π : I → J) (j : J) := univ.filter fun i => π i = j

variable {A : E → I → ℝ} {π : I → J} {b : ℝ}
end RandomTree.Fractional
