import Graceful.Trimming
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

noncomputable section
namespace RandomTree.Fractional
open Finset
open scoped Classical
variable {I E : Type} [Fintype I] [Fintype E]

def shared (A : E → I → ℝ) (i j : I) := univ.filter fun e => A e i = 1 ∧ A e j = 1

end RandomTree.Fractional
