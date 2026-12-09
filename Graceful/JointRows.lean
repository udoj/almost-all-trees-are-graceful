import Graceful.SampleMass
import Graceful.EdgeMarginal
import Graceful.LabelMarginal

/-! The interval construction is independent of the two probabilistic
hypotheses about lists and the placement of the forest. -/
noncomputable section
namespace RandomTree.Joint
open Finset Filter Screen Placement
open scoped Classical Topology

theorem Params.rows {K M : ℕ} {e : ℝ} (a : Params K M e) :
    Rows (K+M+1) K e (joint K M e) :=
  ⟨a.nn,a.support,a.localPart,a.mass,a.labels,a.lengths⟩

theorem jointRows : Screen.JointRows := by
  intro q hq ht ξ hx
  have hq' := density_small hq (by linarith)
  have hh : accuracy q ≤ 1/100 := by
    unfold accuracy
    linarith only [pow_le_one₀ (Placement.density_pos hq).le hq' (n:=4)]
  filter_upwards [eventual_params (accuracy_pos hq) hh hx.1 hx.2.1] with n hn
  obtain ⟨M,hM,a⟩ := hn
  generalize cutoff n ξ = K at *
  subst n
  exact ⟨_,a.rows⟩

theorem intervalWeights : Screen.IntervalWeights := jointRows.moving.interval

end RandomTree.Joint

