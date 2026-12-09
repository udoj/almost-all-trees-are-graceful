# From the paper to the Lean declarations

The main theorem in [TreeClasses.lean](TreeClasses.lean#L388) states the two proportions and their limits. Each row below links a numbered result or section of the paper to a declaration used in its proof and to the page of the distributed PDF.

## Counting trees and prescribing zero (Sections 1–5)

| Result | Page | Lean declaration |
| --- | ---: | --- |
| Theorem 1.1 | [1](TreeClasses.pdf#page=1) | [`Unrooted.bounds`](TreeClasses.lean#L339) |
| Theorem 1.1 | [1](TreeClasses.pdf#page=1) | [`Unrooted.limits`](TreeClasses.lean#L367) |
| Lemma 2.1 | [2](TreeClasses.pdf#page=2) | [`RandomTree.Shapes.exceptions_le`](Graceful/ShapeCounting.lean#L37) |
| Lemma 2.1 | [2](TreeClasses.pdf#page=2) | [`RandomTree.Shapes.rooted_le`](Graceful/ShapeCounting.lean#L58) |
| Lemma 2.2 | [3](TreeClasses.pdf#page=3) | [`RandomTree.Shapes.Species.critical`](Graceful/GrowthCritical.lean#L80) |
| Proposition 2.3 | [3](TreeClasses.pdf#page=3) | [`RandomTree.Shapes.Species.exception_rate`](Graceful/GrowthRate.lean#L31) |
| Section 3 | [4](TreeClasses.pdf#page=4) | [`RandomTree.Prune.initial`](Graceful/FirstFour.lean#L20) |
| Section 3 | [4](TreeClasses.pdf#page=4) | [`RandomTree.Shapes.Species.Coding.make_region`](Graceful/RegionFringe.lean#L77) |
| Lemma 3.1 | [4](TreeClasses.pdf#page=4) | [`RandomTree.Shapes.Species.bad_step`](Graceful/ShapePruneChildren.lean#L177) |
| Lemma 3.1 | [4](TreeClasses.pdf#page=4) | [`RandomTree.Shapes.Species.bad_sum`](Graceful/ShapePrune.lean#L40) |
| Proposition 3.2 | [5](TreeClasses.pdf#page=5) | [`Unrooted.two_tests`](TreeClasses.lean#L189) |
| Proposition 3.2 | [5](TreeClasses.pdf#page=5) | [`RandomTree.Shapes.Species.region_sites`](Graceful/RegionSites.lean#L99) |
| Lemma 4.1 | [6](TreeClasses.pdf#page=6) | [`RandomTree.Shapes.multW_hasSum`](Graceful/PolyaProduct.lean#L40) |
| Lemma 4.1 | [6](TreeClasses.pdf#page=6) | [`RandomTree.Shapes.product_ratio`](Graceful/PolyaRatio.lean#L11) |
| Lemma 4.1 | [6](TreeClasses.pdf#page=6) | [`RandomTree.Shapes.Species.box_gap`](Graceful/BareGap.lean#L37) |
| Lemma 4.2 | [7](TreeClasses.pdf#page=7) | [`RandomTree.Shapes.Species.finite_test`](Graceful/PolyaStability.lean#L49) |
| Lemma 4.2 | [7](TreeClasses.pdf#page=7) | [`RandomTree.Shapes.Species.stability`](Graceful/PolyaStability.lean#L108) |
| Lemma 5.1 | [7](TreeClasses.pdf#page=7) | [`RandomTree.Shapes.Species.hit_summable`](Graceful/PolyaHits.lean#L37) |
| Proposition 5.2 | [8](TreeClasses.pdf#page=8) | [`Unrooted.few_copies`](TreeClasses.lean#L226) |
| Proposition 5.3 | [8](TreeClasses.pdf#page=8) | [`Unrooted.many_visits`](TreeClasses.lean#L253) |
| Proposition 5.3 | [8](TreeClasses.pdf#page=8) | [`RandomTree.Shapes.Species.finite_stop`](Graceful/SpanTail.lean#L11) |
| Lemma 5.4 | [8](TreeClasses.pdf#page=8) | [`RandomTree.Shapes.Species.gap`](Graceful/GrowthGap.lean#L51) |
| Lemma 5.5 | [8](TreeClasses.pdf#page=8) | [`RandomTree.Shapes.ratio_error`](Graceful/PolyaHitsBound.lean#L53) |
| Lemma 5.6 | [9](TreeClasses.pdf#page=9) | [`RandomTree.Shapes.Species.marked_bound`](Graceful/BareSaturation.lean#L56) |
| Lemma 5.7 | [9](TreeClasses.pdf#page=9) | [`RandomTree.Shapes.Species.choose_tilt`](Graceful/SpanGap.lean#L16) |
| Section 5.3 | [10](TreeClasses.pdf#page=10) | [`Unrooted.bad_roots`](TreeClasses.lean#L274) |
| Section 5.3 | [10](TreeClasses.pdf#page=10) | [`Unrooted.unrooted_count`](TreeClasses.lean#L316) |

## Constructing a graceful labelling (Sections 6–7)

| Result | Page | Lean declaration |
| --- | ---: | --- |
| Lemma 6.1 | [11](TreeClasses.pdf#page=11) | [`RandomTree.Tiled.finish`](Graceful/Tiling.lean#L102) |
| Proposition 6.2 | [11](TreeClasses.pdf#page=11) | [`Unrooted.Matching.placement`](TreeClasses.lean#L149) |
| Proposition 6.2 | [11](TreeClasses.pdf#page=11) | [`RandomTree.Shapes.next_order`](Graceful/ShapeFinish.lean#L37) |
| Proposition 6.2 | [11](TreeClasses.pdf#page=11) | [`RandomTree.Shapes.spend`](Graceful/ShapeBudget.lean#L27) |
| Proposition 6.2 | [11](TreeClasses.pdf#page=11) | [`RandomTree.Prune.greedy`](Graceful/Greedy.lean#L21) |
| Proposition 6.2 | [11](TreeClasses.pdf#page=11) | [`Unrooted.Matching.complete`](TreeClasses.lean#L133) |
| Proposition 6.2 | [11](TreeClasses.pdf#page=11) | [`RandomTree.Prune.reciprocal_count`](Graceful/Room.lean#L10) |
| Equation 6.3 | [12](TreeClasses.pdf#page=12) | [`RandomTree.Shapes.make_layout`](Graceful/ShapeLayout.lean#L10) |
| Lemma 6.3 | [12](TreeClasses.pdf#page=12) | [`Unrooted.Matching.Prepared`](TreeClasses.lean#L23) |
| Lemma 6.3 | [12](TreeClasses.pdf#page=12) | [`Unrooted.Matching.prepare_numbers`](TreeClasses.lean#L108) |
| Lemma 6.3 | [12](TreeClasses.pdf#page=12) | [`Unrooted.Matching.prepare_family`](TreeClasses.lean#L95) |
| Lemma 6.3 | [12](TreeClasses.pdf#page=12) | [`Unrooted.Matching.prepare_first`](TreeClasses.lean#L54) |
| Lemma 7.1 | [13](TreeClasses.pdf#page=13) | [`RandomTree.Rounding.simultaneous`](Graceful/Matching.lean#L87) |
| Lemma 7.1 | [13](TreeClasses.pdf#page=13) | [`RandomTree.Rounding.round`](Graceful/Rounding.lean#L47) |
| Lemma 7.2 | [15](TreeClasses.pdf#page=15) | [`RandomTree.Joint.intervalWeights`](Graceful/JointRows.lean#L28) |
| Lemma 7.2 | [15](TreeClasses.pdf#page=15) | [`RandomTree.Supply.uniform_limit`](Graceful/UniformCompletion.lean#L78) |
| Lemma 7.2 | [15](TreeClasses.pdf#page=15) | [`RandomTree.absorb`](Graceful/Absorption.lean#L58) |
| Lemma 7.2 | [15](TreeClasses.pdf#page=15) | [`RandomTree.Supply.finish_tiling`](Graceful/ReserveCost.lean#L11) |
| Lemma 7.2 | [15](TreeClasses.pdf#page=15) | [`RandomTree.Supply.exact_paths`](Graceful/ExactPaths.lean#L11) |
| Lemma 7.2 | [15](TreeClasses.pdf#page=15) | [`RandomTree.Supply.tiling_limit`](Graceful/TilingLimit.lean#L71) |
| Lemma 7.2 | [15](TreeClasses.pdf#page=15) | [`RandomTree.Reserve.reserve_graph`](Graceful/Robust.lean#L88) |
| Lemma 7.2 | [15](TreeClasses.pdf#page=15) | [`RandomTree.parent_switch`](Graceful/Switches.lean#L28) |
| Lemma 7.2 | [15](TreeClasses.pdf#page=15) | [`RandomTree.flexible_of_switches`](Graceful/Switches.lean#L62) |
| Lemma 7.2 | [15](TreeClasses.pdf#page=15) | [`RandomTree.Reserve.universal_reserve`](Graceful/Reserve.lean#L11) |
| Lemma 7.2 | [15](TreeClasses.pdf#page=15) | [`RandomTree.Reserve.Stock.install`](Graceful/Installed.lean#L52) |
| Lemma 7.2 | [15](TreeClasses.pdf#page=15) | [`RandomTree.Supply.tol_bounds`](Graceful/SmallEdits.lean#L23) |
| Lemma 7.3 | [15](TreeClasses.pdf#page=15) | [`RandomTree.Fractional.Transfers.route`](Graceful/Correction.lean#L21) |
| Lemma 7.3 | [15](TreeClasses.pdf#page=15) | [`RandomTree.Fractional.correct_mass`](Graceful/Correction.lean#L59) |
| Lemma 7.3 | [15](TreeClasses.pdf#page=15) | [`RandomTree.Placement.RepairData.perfect`](Graceful/Perfect.lean#L77) |
| Lemma 7.3 | [15](TreeClasses.pdf#page=15) | [`RandomTree.Placement.Counts.perfect`](Graceful/Quantitative.lean#L107) |
| Section 7.3 | [17](TreeClasses.pdf#page=17) | [`RandomTree.Supply.Box.choose_divisor`](Graceful/FromNumbers.lean#L29) |
| Section 7.3 | [17](TreeClasses.pdf#page=17) | [`RandomTree.Shapes.numbers`](Graceful/ShapeCriterion.lean#L11) |
| Lemma 7.4 | [18](TreeClasses.pdf#page=18) | [`RandomTree.Prune.rich_limit`](Graceful/Lists.lean#L81) |
| Section 7.4 | [18](TreeClasses.pdf#page=18) | [`RandomTree.Prune.Periodic.prefix_at`](Graceful/Prefix.lean#L64) |
| Section 7.4 | [18](TreeClasses.pdf#page=18) | [`RandomTree.Prune.Periodic.capacity`](Graceful/TableCounts.lean#L31) |
| Section 7.4 | [18](TreeClasses.pdf#page=18) | [`RandomTree.Prune.Periodic.exception`](Graceful/TableCounts.lean#L42) |
| Section 7.4 | [18](TreeClasses.pdf#page=18) | [`Pendant.Table.sums`](Graceful/PendantChecks.lean#L179) |
| Section 7.4 | [18](TreeClasses.pdf#page=18) | [`RandomTree.Prune.Periodic.progression`](Graceful/FreePairs.lean#L20) |
| Section 7.4 | [18](TreeClasses.pdf#page=18) | [`RandomTree.Supply.Box.Spread.both`](Graceful/BoxConflicts.lean#L62) |
| Section 7.4 | [18](TreeClasses.pdf#page=18) | [`RandomTree.Supply.Box.Levels.one_overlap`](Graceful/LevelCapacity.lean#L13) |
| Section 7.4 | [18](TreeClasses.pdf#page=18) | [`RandomTree.Supply.Box.Pieces.level_pos`](Graceful/LevelCapacity.lean#L49) |
| Section 7.4 | [18](TreeClasses.pdf#page=18) | [`RandomTree.Supply.Box.starL_cap`](Graceful/StarLabel.lean#L127) |
| Section 7.4 | [18](TreeClasses.pdf#page=18) | [`RandomTree.Supply.Box.Pieces.level_lower`](Graceful/LevelWindows.lean#L51) |
| Section 7.4 | [18](TreeClasses.pdf#page=18) | [`RandomTree.Supply.Box.Pieces.blend_bounds`](Graceful/FiniteCosts.lean#L72) |
| Section 7.4 | [18](TreeClasses.pdf#page=18) | [`RandomTree.Supply.Box.Pieces.blend_goals`](Graceful/FiniteCosts.lean#L78) |
| Section 7.4 | [18](TreeClasses.pdf#page=18) | [`RandomTree.Prune.First.failure_le`](Graceful/FirstMatching.lean#L62) |
| Section 7.4 | [18](TreeClasses.pdf#page=18) | [`RandomTree.Supply.Chosen.first_bounds`](Graceful/WindowCounts.lean#L47) |
| Section 7.4 | [18](TreeClasses.pdf#page=18) | [`RandomTree.Supply.Box.bad_size`](Graceful/LevelWindows.lean#L19) |
| Section 7.5 | [22](TreeClasses.pdf#page=22) | [`RandomTree.Supply.FirstBounds.parent_error`](Graceful/FirstBounds.lean#L70) |
| Section 7.5 | [22](TreeClasses.pdf#page=22) | [`RandomTree.Supply.FirstBounds.position_total`](Graceful/PositionLoss.lean#L31) |
| Section 7.5 | [22](TreeClasses.pdf#page=22) | [`RandomTree.Supply.FirstBounds.position_error`](Graceful/PositionLoss.lean#L55) |
| Section 7.5 | [22](TreeClasses.pdf#page=22) | [`RandomTree.Supply.FirstBounds.diff_error`](Graceful/DifferenceLoss.lean#L43) |
| Section 7.5 | [22](TreeClasses.pdf#page=22) | [`RandomTree.Supply.FirstBounds.corrections`](Graceful/FromFirst.lean#L30) |
| Section 7.5 | [22](TreeClasses.pdf#page=22) | [`RandomTree.Prune.Periodic.spare_limit`](Graceful/PairDraw.lean#L117) |
| Section 7.5 | [22](TreeClasses.pdf#page=22) | [`RandomTree.Prune.Periodic.pack_high`](Graceful/EarlyPaths.lean#L55) |
| Section 7.5 | [22](TreeClasses.pdf#page=22) | [`RandomTree.Prune.Periodic.pack_positions`](Graceful/EarlyPaths.lean#L97) |
| Section 7.5 | [22](TreeClasses.pdf#page=22) | [`RandomTree.Supply.Close.spend`](Graceful/CorrectionCost.lean#L48) |
| Section 7.5 | [22](TreeClasses.pdf#page=22) | [`RandomTree.Supply.Corrections.correct`](Graceful/BeforeCorrection.lean#L46) |
| Section 7.5 | [22](TreeClasses.pdf#page=22) | [`Unrooted.Matching.path_partition`](TreeClasses.lean#L43) |
| Section 7.5 | [22](TreeClasses.pdf#page=22) | [`RandomTree.Supply.typical_limit`](Graceful/CountLimit.lean#L10) |
| Section 7.5 | [22](TreeClasses.pdf#page=22) | [`RandomTree.Prune.Periodic.joint_limit`](Graceful/EarlyPaths.lean#L15) |
| Section 7.5 | [22](TreeClasses.pdf#page=22) | [`RandomTree.Supply.safe_depth`](Graceful/CorrectionCost.lean#L19) |

## Individual trees (Section 8)

[Changes.md](Changes.md) links the two theorems in this section to their Lean statements and explains the degree and edge-deletion hypotheses.

## Rounding (Appendix A)

The supplementary estimate for the sum of squared pair weights is linked in [Changes.md](Changes.md).

| Result | Page | Lean declaration |
| --- | ---: | --- |
| Appendix A | [27](TreeClasses.pdf#page=27) | [`RandomTree.Rounding.discrepancy_drift`](Graceful/Evolution.lean#L123) |
| Appendix A | [27](TreeClasses.pdf#page=27) | [`RandomTree.Rounding.vertex_drift`](Graceful/VertexEnergy.lean#L73) |
| Appendix A | [27](TreeClasses.pdf#page=27) | [`RandomTree.Rounding.objectives_drift`](Graceful/Objectives.lean#L89) |
| Appendix A | [27](TreeClasses.pdf#page=27) | [`RandomTree.Rounding.minimum_principle`](Graceful/Drift.lean#L92) |
| Appendix A | [27](TreeClasses.pdf#page=27) | [`RandomTree.Rounding.saturated`](Graceful/Potential.lean#L74) |
