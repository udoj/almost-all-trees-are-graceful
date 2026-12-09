import Graceful.PathEstimate

noncomputable section
namespace RandomTree.Placement
open Finset Function Colour Real Filter
open scoped Classical Topology
variable {N : ℕ} {w : Triple N → ℝ} {B ε : ℝ}

theorem failure_limit (he : 0 < ε) :
    Tendsto (fun n : ℕ => 20*(n:ℝ) * exp (-(ε^2)*n/1024)) atTop (𝓝 0) := by
  let c := ε^2/1024
  have hc : 0 < c := by unfold c; positivity
  have ht := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul (20/c)
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro n
  simp only [comp_apply,pow_one]
  rw [show -(ε^2)*(n:ℝ)/1024 = -(c*n) by unfold c; ring]
  field_simp
  ring

end RandomTree.Placement
