import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-! Incidence loads and coordinate bounds for the fractional matching. -/
noncomputable section
namespace RandomTree.Fractional
open Finset
open scoped Classical
variable {I E : Type} [Fintype I] [Fintype E]

def loads (A : E → I → ℝ) : (E → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun w := ∑ e, w e • A e
  map_add' w v := by simp [add_smul,sum_add_distrib]
  map_smul' t w := by simp [smul_sum,mul_smul]

def box (E : Type) (C : ℝ) := Set.Icc (0:E → ℝ) (fun _ => C)
def basis (i : I) : I → ℝ := fun j => if i = j then 1 else 0
end RandomTree.Fractional
