import Graceful.Alternative
import Graceful.Rounding

/-! Separation, trimming and simultaneous rounding give a finite alternative
between an integral packing and normalized prices. -/
noncomputable section
namespace RandomTree.Fractional
open Finset Rounding
open scoped Classical
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]

def matrix (s : E → Finset I) (e : E) (v : I) := inc s v e

omit [Fintype I] [DecidableEq E] in
theorem matrix_shared (s : E → Finset I) (u v : I) :
    shared (matrix s) u v = univ.filter fun e => u ∈ s e ∧ v ∈ s e := by
  ext e
  simp [shared,matrix,inc]

omit [Fintype I] [DecidableEq E] in
theorem link_shared (s : E → Finset I) (w : E → ℝ) (u v : I) :
    link s w u v = ∑ e ∈ shared (matrix s) u v, w e := by
  rw [link,load,matrix_shared,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases hu : u ∈ s e <;> by_cases hv : v ∈ s e <;> simp [inc,hu,hv]

omit [Fintype E] [DecidableEq E] in
theorem matrix_sum (s : E → Finset I) (π : I → Fin 3) (e : E) (j : Fin 3) :
    (∑ i ∈ fiber π j, matrix s e i) = (((s e).filter (fun i => π i = j)).card:ℝ) := by
  simp only [fiber,matrix,inc,sum_boole]
  congr 2
  ext i
  simp [and_comm]

end RandomTree.Fractional
