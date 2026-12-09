import Graceful.Normalization

/-! A single simultaneous reduction of all edge weights removes overload.
The total weight lost is bounded by the total initial excess. -/
noncomputable section
namespace RandomTree.Fractional
open Finset
open scoped Classical
variable {I E : Type} [Fintype I] [Fintype E] {A : E → I → ℝ} {w : E → ℝ}

omit [Fintype I] in
theorem load_eq (A : E → I → ℝ) (w : E → ℝ) (i : I) :
    loads A w i = ∑ e, w e * A e i := by
  change (∑ e, w e • A e) i = _
  simp [sum_apply]

end RandomTree.Fractional
