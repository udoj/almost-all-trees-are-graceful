import Graceful.SpanGap
import Graceful.PolyaStability

/-! A cutoff tending to infinity changes no fixed finite tree eventually. -/
noncomputable section
namespace RandomTree.Shapes.Species
open Filter
open scoped Topology
variable {T : Type} (S : Species T) {z a : ℝ}

theorem finite_stop (hz : 0 < z) (ha : 1 < a) (hza : z*a < 1)
    (hs : Summable (S.wt z a (S.liftCount S.bare)))
    (hB : (∑' x, S.wt z a (S.liftCount S.bare) x) < 1) :
    ∀ᶠ L : ℕ in atTop, Summable (S.wt z a (S.span L)) ∧
      (∑' x, S.wt z a (S.span L) x) ≤ 1 := by
  have he : S.wt z a (S.liftCount S.bare) =
      fun x => z*a*multW (S.wt z a S.bare) (S.kids x) := funext (S.wt_lift z a _)
  rw [he] at hs hB
  have ht (x) : Tendsto (fun L => S.wt z a (S.span L) x) atTop (𝓝 (S.wt z a S.bare x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (S.size x)] with L hL
    unfold wt
    rw [S.span_small (L:=L) x (by omega)]
  filter_upwards [S.stability (by positivity) hza (S.wt_nonneg hz ha.le S.bare)
    (fun x => (S.wt_small hz ha.le hza S.bare_le x).trans_lt hza)
    hs hB tendsto_const_nhds (u:=fun L => S.wt z a (S.span L)) ht] with L h
  refine h (S.wt_nonneg hz ha.le _) (S.wt_bound hz ha.le (S.span_le L)) ?_
  intro x
  rw [← S.wt_lift]
  apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le _) (pow_nonneg hz.le _)
  rw [S.span_eq]
  unfold liftCount
  split <;> omega

end RandomTree.Shapes.Species
