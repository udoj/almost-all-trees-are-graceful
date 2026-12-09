import Distance
import AverageRounding

-- Absorption.lean
#print axioms RandomTree.ready_of_parts
#print axioms RandomTree.spend
#print axioms RandomTree.absorb

-- AfterEdits.lean
#print axioms RandomTree.Reserve.Sparse.edits
#print axioms RandomTree.Reserve.Large.tests
#print axioms RandomTree.Reserve.Sparse.setup

-- AggregateBounds.lean
#print axioms RandomTree.Supply.Split.Bounds.weighted

-- Allocate.lean
#print axioms RandomTree.Reserve.Fresh.join
#print axioms RandomTree.Reserve.Make.map
#print axioms RandomTree.Reserve.Make.seq
#print axioms RandomTree.Reserve.Supply.start
#print axioms RandomTree.Reserve.Supply.make
#print axioms RandomTree.Reserve.make_zero
#print axioms RandomTree.Reserve.make_sum

-- Alternative.lean

-- Attach.lean
#print axioms RandomTree.Reserve.Stock.attach
#print axioms RandomTree.Reserve.hole_role
#print axioms RandomTree.Reserve.Stock.one
#print axioms RandomTree.Reserve.Stock.four

-- Bands.lean
#print axioms RandomTree.Joint.Params.win
#print axioms RandomTree.Joint.Params.nonnegative
#print axioms RandomTree.Joint.Params.weight_sum
#print axioms RandomTree.Joint.Params.wle
#print axioms RandomTree.Joint.Params.trunc
#print axioms RandomTree.Joint.Params.active
#print axioms RandomTree.Joint.Params.gap

-- BareEstimate.lean
#print axioms RandomTree.Shapes.Species.bare_le
#print axioms RandomTree.Shapes.Species.bareWeight_ge
#print axioms RandomTree.Shapes.Species.bare_sum

-- BareGap.lean
#print axioms RandomTree.Shapes.multW_mono
#print axioms RandomTree.Shapes.multW_gap
#print axioms RandomTree.Shapes.Species.box_gap

-- BareRatio.lean
#print axioms RandomTree.Shapes.Species.ratio_gap
#print axioms RandomTree.Shapes.Species.bareDelta_nonneg
#print axioms RandomTree.Shapes.Species.bare_ratio

-- BareSaturation.lean
#print axioms RandomTree.Shapes.Species.marked_bound

-- BeforeCorrection.lean
#print axioms RandomTree.Supply.allowance_before
#print axioms RandomTree.Supply.keep_before
#print axioms RandomTree.Supply.Corrections.correct

-- BlockAverage.lean
#print axioms RandomTree.Shear.mem_preimage
#print axioms RandomTree.Shear.block_size
#print axioms RandomTree.Shear.block_ratio
#print axioms RandomTree.Shear.block_upper
#print axioms RandomTree.Shear.block_lower

-- BlockMass.lean
#print axioms RandomTree.Shear.Cell.nn
#print axioms RandomTree.Shear.Cell.close
#print axioms RandomTree.Shear.Cell.stationary_mean
#print axioms RandomTree.Shear.Cell.moving_mean

-- BoxAtoms.lean
#print axioms RandomTree.Supply.Box.mark_sum
#print axioms RandomTree.Supply.Box.expect_sum
#print axioms RandomTree.Supply.Box.at_one
#print axioms RandomTree.Supply.Box.Spread.dist
#print axioms RandomTree.Supply.Box.Spread.local_atom
#print axioms RandomTree.Supply.Box.Spread.atom
#print axioms RandomTree.Supply.Box.separate_deps
#print axioms RandomTree.Supply.Box.Spread.joint_aux
#print axioms RandomTree.Supply.Box.Spread.joint
#print axioms RandomTree.Supply.Box.Spread.collision

-- BoxConflicts.lean
#print axioms RandomTree.Supply.Box.yes
#print axioms RandomTree.Supply.Box.no
#print axioms RandomTree.Supply.Box.Spread.invalid
#print axioms RandomTree.Supply.Box.Spread.occurs
#print axioms RandomTree.Supply.Box.Spread.both

-- BoxDeletion.lean
#print axioms RandomTree.Supply.Box.Family.nn
#print axioms RandomTree.Supply.Box.Family.eval_mono
#print axioms RandomTree.Supply.Box.Family.eval_sum
#print axioms RandomTree.Supply.Box.Family.split_sum
#print axioms RandomTree.Supply.Box.Family.upper
#print axioms RandomTree.Supply.Box.Family.lower
#print axioms RandomTree.Supply.Box.Family.total

-- BoxDuo.lean
#print axioms RandomTree.Supply.Box.avg_add
#print axioms RandomTree.Supply.Box.avg_div
#print axioms RandomTree.Supply.Box.avg_congr
#print axioms RandomTree.Supply.Box.target_sum
#print axioms RandomTree.Supply.Box.duo_formula
#print axioms RandomTree.Supply.Box.range_off_sum

-- BoxFamily.lean
#print axioms RandomTree.Supply.Box.avail_region
#print axioms RandomTree.Supply.Box.Family.uses
#print axioms RandomTree.Supply.Box.Family.ticket
#print axioms RandomTree.Supply.Box.Family.typeAt
#print axioms RandomTree.Supply.Box.Family.assigned
#print axioms RandomTree.Supply.Box.Family.fresh
#print axioms RandomTree.Supply.Box.Family.length_lt
#print axioms RandomTree.Supply.Box.Family.rank

-- BoxLaw.lean
#print axioms RandomTree.Supply.Box.offset_place
#print axioms RandomTree.Supply.Box.place_offset
#print axioms RandomTree.Supply.Box.offset_eq
#print axioms RandomTree.Supply.Box.apart_length
#print axioms RandomTree.Supply.Box.off_mean
#print axioms RandomTree.Supply.Box.off_value
#print axioms RandomTree.Supply.Box.off_range
#print axioms RandomTree.Supply.Box.support
#print axioms RandomTree.Supply.Box.duo_comm
#print axioms RandomTree.Supply.Box.edge_prob

-- BoxLimit.lean
#print axioms RandomTree.Supply.Box.large_eventually
#print axioms RandomTree.Supply.Box.uniform_grid

-- BoxLoads.lean
#print axioms RandomTree.Supply.Box.count_ge
#print axioms RandomTree.Supply.Box.count_total
#print axioms RandomTree.Supply.Box.count_image
#print axioms RandomTree.Supply.Box.marginal
#print axioms RandomTree.Supply.Box.Family.labels
#print axioms RandomTree.Supply.Box.Family.differences
#print axioms RandomTree.Supply.Box.Family.boundaries

-- BoxPairs.lean
#print axioms RandomTree.Supply.Box.Family.pair_inc
#print axioms RandomTree.Supply.Box.Family.link_eq
#print axioms RandomTree.Supply.Box.Family.link_ticket
#print axioms RandomTree.Supply.Box.Family.link_slots
#print axioms RandomTree.Supply.Box.Family.link_le
#print axioms RandomTree.Supply.Box.Family.token_le

-- BoxPlan.lean
#print axioms RandomTree.Supply.Box.Family.Bounds.unit
#print axioms RandomTree.Supply.Box.Family.Bounds.agg
#print axioms RandomTree.Supply.Box.Family.Bounds.convert

-- BoxRoles.lean
#print axioms RandomTree.Supply.Box.short
#print axioms RandomTree.Supply.Box.key_num
#print axioms RandomTree.Supply.Box.edge_ends
#print axioms RandomTree.Supply.Box.deps_nonempty
#print axioms RandomTree.Supply.Box.deps_inj
#print axioms RandomTree.Supply.Box.unchanged
#print axioms RandomTree.Supply.Box.mark_nn
#print axioms RandomTree.Supply.Box.mark_le
#print axioms RandomTree.Supply.Box.mark_mono
#print axioms RandomTree.Supply.Box.mark_exists

-- BoxScores.lean
#print axioms RandomTree.Supply.Box.depth_exists
#print axioms RandomTree.Supply.Box.pair_cost
#print axioms RandomTree.Supply.Box.Family.size_parts
#print axioms RandomTree.Supply.Box.Family.score_range
#print axioms RandomTree.Supply.Box.Family.totals

-- Branches.lean
#print axioms RandomTree.Prune.Rooted.Below.dep
#print axioms RandomTree.Prune.Rooted.Below.all
#print axioms RandomTree.Prune.Rooted.Below.parent
#print axioms RandomTree.Prune.Rooted.Below.child
#print axioms RandomTree.Prune.Rooted.Below.trans
#print axioms RandomTree.Prune.Rooted.Below.boundary

-- BridgeCounts.lean
#print axioms RandomTree.Supply.gap_inj
#print axioms RandomTree.Supply.gap_small
#print axioms RandomTree.Supply.interval_away
#print axioms RandomTree.Supply.drop_bad
#print axioms RandomTree.Supply.Size.bridge_test
#print axioms RandomTree.Supply.Size.bridges

-- Catalogue.lean
#print axioms RandomTree.Prune.Catalogue.apart
#print axioms RandomTree.Prune.Catalogue.spare

-- Choices.lean
#print axioms RandomTree.Reserve.routes_bound
#print axioms RandomTree.Reserve.Edits.position
#print axioms RandomTree.Reserve.Edits.free
#print axioms RandomTree.Reserve.Edits.length
#print axioms RandomTree.Reserve.Edits.paths

-- ChosenPieces.lean
#print axioms RandomTree.Supply.Chosen.vertices_eq
#print axioms RandomTree.Supply.Chosen.differences_eq
#print axioms RandomTree.Supply.Chosen.position_colour
#print axioms RandomTree.Supply.Chosen.protected_pos
#print axioms RandomTree.Supply.Chosen.disjoint_lengths
#print axioms RandomTree.Supply.Chosen.window_le
#print axioms RandomTree.Supply.Chosen.parent_hits

-- Collisions.lean
#print axioms RandomTree.Placement.failure_limit

-- ColourCounts.lean
#print axioms RandomTree.Supply.sample_cost
#print axioms RandomTree.Supply.sample_error
#print axioms RandomTree.Supply.typical_of_tests

-- ColourPacking.lean
#print axioms RandomTree.Restricted.Slack.exposures
#print axioms RandomTree.Restricted.Slack.packing
#print axioms RandomTree.Restricted.objectives
#print axioms RandomTree.Restricted.Slack.success
#print axioms RandomTree.Restricted.coloured_rounding

-- Columns.lean
#print axioms RandomTree.Reserve.Light.par
#print axioms RandomTree.Reserve.Light.loc
#print axioms RandomTree.Reserve.Light.dist
#print axioms RandomTree.Reserve.Samples.trivial
#print axioms RandomTree.Reserve.hub_samples
#print axioms RandomTree.Reserve.aux_samples

-- CommonLists.lean
#print axioms RandomTree.Supply.site_part
#print axioms RandomTree.Supply.central_site
#print axioms RandomTree.Supply.regular_site
#print axioms RandomTree.Supply.common_site
#print axioms RandomTree.Supply.common_diff
#print axioms RandomTree.Supply.all_common

-- Comparisons.lean
#print axioms RandomTree.Fractional.load_basis
#print axioms RandomTree.Fractional.Comparisons.link_load
#print axioms RandomTree.Fractional.Comparisons.count_bound
#print axioms RandomTree.Fractional.Comparisons.traffic_le

-- Completion.lean
#print axioms RandomTree.Core.disjoint
#print axioms RandomTree.Core.balanced
#print axioms RandomTree.Core.realize
#print axioms RandomTree.Core.finish

-- ComponentCover.lean
#print axioms RandomTree.Supply.Box.partition_exists
#print axioms RandomTree.Supply.Box.Parts.uniq
#print axioms RandomTree.Supply.Box.Parts.closed
#print axioms RandomTree.Supply.Box.Parts.count
#print axioms RandomTree.Supply.Box.Parts.edge_count

-- Concentration.lean
#print axioms RandomTree.Colour.mean_gap
#print axioms RandomTree.Colour.smooth_changes
#print axioms RandomTree.Colour.smooth_depends
#print axioms RandomTree.Colour.mgf_aux
#print axioms RandomTree.Colour.mgf
#print axioms RandomTree.Colour.upper
#print axioms RandomTree.Colour.two_sided

-- Coordinates.lean
#print axioms RandomTree.Joint.Params.valid
#print axioms RandomTree.Joint.Params.axis_bound

-- CoreCompletion.lean
#print axioms RandomTree.Supply.trimmed
#print axioms RandomTree.Supply.corrections_of_error

-- CoreRoom.lean

-- Corrected.lean

-- Correction.lean
#print axioms RandomTree.Fractional.Transfers.route
#print axioms RandomTree.Fractional.load_part
#print axioms RandomTree.Fractional.correct_mass

-- CorrectionCost.lean
#print axioms RandomTree.Supply.Close.relax
#print axioms RandomTree.Supply.safe_depth
#print axioms RandomTree.Supply.spent_ends
#print axioms RandomTree.Supply.Close.spend

-- Cost.lean
#print axioms RandomTree.Placement.spread_budget
#print axioms RandomTree.Placement.correction_cost
#print axioms RandomTree.Placement.correction_ratio
#print axioms RandomTree.Placement.weight_cap

-- CountLimit.lean
#print axioms RandomTree.Supply.typical_limit
#print axioms RandomTree.Supply.prob_either

-- Cut.lean
#print axioms RandomTree.Prune.Sites.cut
#print axioms RandomTree.Prune.Cut.path_dist
#print axioms RandomTree.Prune.Cut.common_root
#print axioms RandomTree.Prune.Cut.x_inj
#print axioms RandomTree.Prune.Cut.y_inj
#print axioms RandomTree.Prune.Cut.apart
#print axioms RandomTree.Prune.Cut.locate
#print axioms RandomTree.Prune.Cut.root_ball
#print axioms RandomTree.Prune.Cut.parent_mem
#print axioms RandomTree.Prune.Cut.star_ball
#print axioms RandomTree.Prune.Cut.size

-- CutEdges.lean
#print axioms RandomTree.Prune.Cut.out_x
#print axioms RandomTree.Prune.Cut.out_y
#print axioms RandomTree.Prune.Cut.spoke_size
#print axioms RandomTree.Prune.Cut.tip_size
#print axioms RandomTree.Prune.Cut.outer_apart
#print axioms RandomTree.Prune.Cut.inner_apart
#print axioms RandomTree.Prune.Cut.at_removed
#print axioms RandomTree.Prune.Cut.partition
#print axioms RandomTree.Prune.Cut.inner_size
#print axioms RandomTree.Prune.Cut.balance

-- DensityRoom.lean
#print axioms RandomTree.Supply.Box.denom_size
#print axioms RandomTree.Supply.Box.Slack.bound
#print axioms RandomTree.Supply.Box.role0
#print axioms RandomTree.Supply.Box.role1
#print axioms RandomTree.Supply.Box.role2
#print axioms RandomTree.Supply.Box.Retained.fits

-- Deposition.lean
#print axioms RandomTree.Shear.tip_div
#print axioms RandomTree.Shear.Cell.deposition

-- DepthEdits.lean
#print axioms RandomTree.Placement.Tame.other
#print axioms RandomTree.Placement.uniform_impact
#print axioms RandomTree.Placement.local_impact
#print axioms RandomTree.Placement.sparse_impact

-- Diagonal.lean
#print axioms RandomTree.Joint.prob_eq
#print axioms RandomTree.Joint.prob_nn
#print axioms RandomTree.Joint.avg_congr
#print axioms RandomTree.Joint.avg_sub
#print axioms RandomTree.Joint.avg_add
#print axioms RandomTree.Joint.avg_mul
#print axioms RandomTree.Joint.Params.prob_bound
#print axioms RandomTree.Joint.Params.mass_part

-- DiffRates.lean
#print axioms RandomTree.Supply.Box.sum_edges
#print axioms RandomTree.Supply.Box.Pieces.left_edges
#print axioms RandomTree.Supply.Box.Pieces.right_edges

-- DifferenceCount.lean
#print axioms RandomTree.Supply.within_domain
#print axioms RandomTree.Supply.Size.byDiff
#print axioms RandomTree.Supply.Size.pool_size
#print axioms RandomTree.Supply.width_small
#print axioms RandomTree.Supply.width_large

-- DifferenceLinks.lean
#print axioms RandomTree.Supply.pair_from_shift
#print axioms RandomTree.Supply.Size.shift
#print axioms RandomTree.Supply.Size.differences

-- DifferenceLoss.lean
#print axioms RandomTree.Supply.still_free
#print axioms RandomTree.Supply.FirstBounds.spent_diff
#print axioms RandomTree.Supply.FirstBounds.diff_error
#print axioms RandomTree.Supply.FirstBounds.targets

-- DisjointPaths.lean
#print axioms RandomTree.Reserve.pack_of_many
#print axioms RandomTree.Reserve.Pack.hit
#print axioms RandomTree.Reserve.close.many
#print axioms RandomTree.Reserve.pack_singles
#print axioms RandomTree.Reserve.close.singles_count

-- Drift.lean
#print axioms RandomTree.Rounding.Drift.mono
#print axioms RandomTree.Rounding.Drift.add
#print axioms RandomTree.Rounding.Drift.scale
#print axioms RandomTree.Rounding.drift_sum
#print axioms RandomTree.Rounding.drift_square
#print axioms RandomTree.Rounding.right_min
#print axioms RandomTree.Rounding.minimum_principle

-- EarlyPaths.lean
#print axioms RandomTree.Prune.Periodic.joint_limit
#print axioms RandomTree.Prune.Periodic.pack_targets
#print axioms RandomTree.Prune.Periodic.pack_high
#print axioms RandomTree.Prune.Periodic.pack_positions

-- EdgeBijection.lean
#print axioms RandomTree.edge_bijection

-- EdgeChoices.lean
#print axioms RandomTree.Supply.moved
#print axioms RandomTree.Supply.Size.arm
#print axioms RandomTree.Supply.Size.pairs
#print axioms RandomTree.Supply.Size.choices

-- EdgeMarginal.lean
#print axioms RandomTree.Joint.Params.length_bound
#print axioms RandomTree.Joint.Params.lengths

-- Edited.lean
#print axioms RandomTree.Placement.byParent_size
#print axioms RandomTree.Placement.byParent_inside
#print axioms RandomTree.Placement.density_pos
#print axioms RandomTree.Placement.density_small

-- EditedSupply.lean
#print axioms RandomTree.Supply.Size.all_tests
#print axioms RandomTree.Supply.Size.edited
#print axioms RandomTree.Supply.Size.failure

-- EndIntervals.lean
#print axioms RandomTree.Supply.indices_card
#print axioms RandomTree.Supply.full_count
#print axioms RandomTree.Supply.ends_count
#print axioms RandomTree.Supply.EndBounds.sparse

-- EndLoss.lean
#print axioms RandomTree.Prune.Prefix.position_bound

-- Ends.lean
#print axioms RandomTree.Reserve.low_inj
#print axioms RandomTree.Reserve.high_inj
#print axioms RandomTree.Reserve.at_most_one
#print axioms RandomTree.Reserve.ends_exposure
#print axioms RandomTree.Reserve.ends_mean
#print axioms RandomTree.Reserve.pairs_bound
#print axioms RandomTree.Reserve.avoid_two
#print axioms RandomTree.Reserve.pair_survives

-- Evolution.lean
#print axioms RandomTree.Rounding.active_of_ne
#print axioms RandomTree.Rounding.active_insert
#print axioms RandomTree.Rounding.active_new
#print axioms RandomTree.Rounding.weight_after
#print axioms RandomTree.Rounding.weight_deriv
#print axioms RandomTree.Rounding.discrepancy_deriv
#print axioms RandomTree.Rounding.discrepancy_after
#print axioms RandomTree.Rounding.removal_sum
#print axioms RandomTree.Rounding.derivative_cancel
#print axioms RandomTree.Rounding.discrepancy_drift

-- ExactPaths.lean
#print axioms RandomTree.Supply.exact_paths

-- Exchange.lean
#print axioms RandomTree.Reserve.Stock.between
#print axioms RandomTree.Reserve.Stock.positions
#print axioms RandomTree.Reserve.Stock.lengths
#print axioms RandomTree.Reserve.Stock.exchange

-- Expansion.lean
#print axioms RandomTree.Reserve.exp_one
#print axioms RandomTree.Reserve.choose_scaled
#print axioms RandomTree.Reserve.union_estimate
#print axioms RandomTree.Reserve.card_intoSet
#print axioms RandomTree.Reserve.event_card
#print axioms RandomTree.Reserve.bad_card
#print axioms RandomTree.Reserve.bad_bound
#print axioms RandomTree.Reserve.expansion

-- Exposure.lean
#print axioms RandomTree.Placement.impact_add
#print axioms RandomTree.Placement.impact_bound
#print axioms RandomTree.Placement.impact_zero

-- ExtendedStar.lean
#print axioms RandomTree.Prune.one_step
#print axioms RandomTree.Prune.outward
#print axioms RandomTree.Prune.StarAt.extend

-- FillCore.lean

-- FiniteCosts.lean
#print axioms RandomTree.Supply.Box.Limits.initial_count
#print axioms RandomTree.Supply.Box.Limits.loss
#print axioms RandomTree.Supply.Box.Limits.bound
#print axioms RandomTree.Supply.Box.Limits.room_budget
#print axioms RandomTree.Supply.Box.Limits.window
#print axioms RandomTree.Supply.Box.Pieces.blend_bounds
#print axioms RandomTree.Supply.Box.Pieces.blend_goals

-- FirstBounds.lean
#print axioms RandomTree.Supply.filled_balance
#print axioms RandomTree.Supply.filled_parent_card
#print axioms RandomTree.Supply.missed_card
#print axioms RandomTree.Supply.FirstBounds.free_left
#print axioms RandomTree.Supply.FirstBounds.parent_error

-- FirstFour.lean
#print axioms RandomTree.Prune.configurations
#print axioms RandomTree.Prune.initial

-- FirstMatching.lean
#print axioms RandomTree.Prune.paint_injective
#print axioms RandomTree.Prune.paint_mass
#print axioms RandomTree.Prune.paint_prob
#print axioms RandomTree.Prune.First.failure_le
#print axioms RandomTree.Prune.First.covers

-- Five.lean
#print axioms RandomTree.Fractional.matrix_shared
#print axioms RandomTree.Fractional.link_shared
#print axioms RandomTree.Fractional.matrix_sum

-- FixedSlot.lean
#print axioms RandomTree.Reserve.ray
#print axioms RandomTree.Reserve.edge_samples
#print axioms RandomTree.Reserve.fixed_samples

-- FlatBounds.lean
#print axioms RandomTree.Screen.FlatRange.width
#print axioms RandomTree.Screen.FlatRange.mass
#print axioms RandomTree.Screen.FlatRange.edge
#print axioms RandomTree.Screen.FlatRange.size
#print axioms RandomTree.Screen.FlatRange.lower
#print axioms RandomTree.Screen.FlatRange.bound
#print axioms RandomTree.Screen.domain_live

-- FlatCount.lean
#print axioms RandomTree.Screen.pairs_size
#print axioms RandomTree.Screen.flat_rev
#print axioms RandomTree.Screen.flat_nn
#print axioms RandomTree.Screen.flat_le
#print axioms RandomTree.Screen.flat_sum_y
#print axioms RandomTree.Screen.flat_sum_x
#print axioms RandomTree.Screen.flat_total

-- FlatLoad.lean
#print axioms RandomTree.Screen.raw_flat
#print axioms RandomTree.Screen.raw_flat_max
#print axioms RandomTree.Screen.flat_parent
#print axioms RandomTree.Screen.flat_position
#print axioms RandomTree.Screen.flat_difference
#print axioms RandomTree.Screen.diff_window

-- Forest.lean
#print axioms RandomTree.Prune.Cut.free_counts

-- ForestBounds.lean
#print axioms RandomTree.Prune.edge_cost
#print axioms RandomTree.Prune.forest_edges
#print axioms RandomTree.Prune.Cut.retained

-- ForestGrid.lean
#print axioms RandomTree.Supply.Box.plain_mem
#print axioms RandomTree.Supply.Box.plain_size
#print axioms RandomTree.Supply.Box.forest_support
#print axioms RandomTree.Supply.Box.forest_atom
#print axioms RandomTree.Supply.Box.forest_label
#print axioms RandomTree.Supply.Box.forest_dist
#print axioms RandomTree.Supply.Box.forest_formula

-- ForestProfile.lean
#print axioms RandomTree.Supply.Box.duo_zero
#print axioms RandomTree.Supply.Box.forest_zero
#print axioms RandomTree.Supply.Box.forest_cap
#print axioms RandomTree.Supply.Box.forest_exact
#print axioms RandomTree.Supply.Box.bipartition

-- FractionalCompletion.lean
#print axioms RandomTree.Placement.finalCap_pos
#print axioms RandomTree.Placement.testScale_pos
#print axioms RandomTree.Placement.trialMax_pos
#print axioms RandomTree.Placement.trial_tol
#print axioms RandomTree.Placement.IntegerPlan.trial_bound
#print axioms RandomTree.Placement.IntegerPlan.simultaneous

-- FrameBound.lean
#print axioms RandomTree.Reserve.row_mean
#print axioms RandomTree.Reserve.all_samples
#print axioms RandomTree.Reserve.sample_limit

-- Frames.lean
#print axioms RandomTree.Reserve.light_empty
#print axioms RandomTree.Reserve.Light.adjoin
#print axioms RandomTree.Reserve.Light.weaken
#print axioms RandomTree.Reserve.shade_eq
#print axioms RandomTree.Reserve.row_exposure
#print axioms RandomTree.Reserve.rows_survive

-- FreeLabels.lean
#print axioms RandomTree.Prune.Layout.isolated
#print axioms RandomTree.Prune.Layout.isolated_piece
#print axioms RandomTree.Prune.assign

-- FreePairs.lean
#print axioms RandomTree.Prune.Periodic.progression

-- FreeParents.lean
#print axioms RandomTree.Prune.Cut.parent_nearby
#print axioms RandomTree.Prune.Cut.extra
#print axioms RandomTree.Prune.Cut.distinct_extra

-- FreeResidues.lean
#print axioms RandomTree.Prune.Periodic.pad_shift
#print axioms RandomTree.Prune.Periodic.pad_le
#print axioms RandomTree.Prune.Periodic.free_not_tip
#print axioms RandomTree.Prune.Periodic.eq_slot
#print axioms RandomTree.Prune.Periodic.unused
#print axioms RandomTree.Prune.Periodic.supported

-- FromColour.lean

-- FromFirst.lean
#print axioms RandomTree.Supply.FirstBounds.error
#print axioms RandomTree.Supply.FirstBounds.corrections

-- FromNumbers.lean
#print axioms RandomTree.Supply.Box.choose_divisor

-- Gluing.lean
#print axioms RandomTree.Prune.Piece.union_disjoint
#print axioms RandomTree.Prune.Piece.Glued.apart
#print axioms RandomTree.Prune.Piece.glue

-- GoodDraw.lean
#print axioms RandomTree.Reserve.exp_decay
#print axioms RandomTree.Reserve.good_limit
#print axioms RandomTree.Reserve.thinning_limit

-- Greedy.lean
#print axioms RandomTree.Prune.greedy

-- GreedyBudget.lean

-- GreedyChoice.lean
#print axioms RandomTree.Prune.same_gap
#print axioms RandomTree.Prune.blocked_count
#print axioms RandomTree.Prune.choose_fresh

-- GreedyStep.lean
#print axioms RandomTree.Prune.internal_mono
#print axioms RandomTree.Prune.same_length
#print axioms RandomTree.Prune.old_or_new
#print axioms RandomTree.Prune.Extension.chain
#print axioms RandomTree.Prune.Valid.step

-- GroupBounds.lean
#print axioms RandomTree.Supply.groupShare_pos
#print axioms RandomTree.Supply.Size.group
#print axioms RandomTree.Supply.Size.groups

-- GrowthCritical.lean
#print axioms RandomTree.Shapes.Species.graft_propagate
#print axioms RandomTree.Shapes.Species.graft_growth
#print axioms RandomTree.Shapes.Species.half_weight
#print axioms RandomTree.Shapes.Species.critical

-- GrowthGap.lean
#print axioms RandomTree.Shapes.Species.below_box
#print axioms RandomTree.Shapes.Species.gap

-- GrowthGlue.lean
#print axioms RandomTree.Shapes.Species.graft_size
#print axioms RandomTree.Shapes.Species.graft_inj
#print axioms RandomTree.Shapes.Species.graft_lower
#print axioms RandomTree.Shapes.Species.inhabited_level
#print axioms RandomTree.Shapes.Species.cover_step
#print axioms RandomTree.Shapes.Species.box_quarter

-- GrowthRate.lean
#print axioms RandomTree.Shapes.absorb_order
#print axioms RandomTree.Shapes.Species.exception_rate

-- Incidence.lean
#print axioms RandomTree.Rounding.inc_nn
#print axioms RandomTree.Rounding.hit_nn
#print axioms RandomTree.Rounding.hit_symm
#print axioms RandomTree.Rounding.load_nn
#print axioms RandomTree.Rounding.amount_nn
#print axioms RandomTree.Rounding.lost_nn
#print axioms RandomTree.Rounding.amount_insert
#print axioms RandomTree.Rounding.union_le
#print axioms RandomTree.Rounding.amount_le
#print axioms RandomTree.Rounding.lost_le
#print axioms RandomTree.Rounding.lost_mem
#print axioms RandomTree.Rounding.overlap_le
#print axioms RandomTree.Rounding.sum_inc
#print axioms RandomTree.Rounding.mass_le

-- Independent.lean
#print axioms RandomTree.Colour.constant
#print axioms RandomTree.Colour.mono
#print axioms RandomTree.Colour.add
#print axioms RandomTree.Colour.sub
#print axioms RandomTree.Colour.mul
#print axioms RandomTree.Colour.exchange
#print axioms RandomTree.Colour.expectation_exp
#print axioms RandomTree.Colour.symmetrize
#print axioms RandomTree.Colour.resample

-- Installed.lean
#print axioms RandomTree.Reserve.Stock.ready
#print axioms RandomTree.Reserve.Stock.install

-- IntegerPlan.lean
#print axioms RandomTree.Placement.pathCap_pos
#print axioms RandomTree.Placement.IntegerPlan.adjust
#print axioms RandomTree.Placement.IntegerPlan.flat_bound
#print axioms RandomTree.Placement.IntegerPlan.depth_bound
#print axioms RandomTree.Placement.adjusted_add
#print axioms RandomTree.Placement.IntegerPlan.bound
#print axioms RandomTree.Placement.IntegerPlan.edits

-- Interval.lean
#print axioms RandomTree.Screen.prob_le
#print axioms RandomTree.Screen.law_lower
#print axioms RandomTree.Screen.accuracy_pos

-- Inventory.lean
#print axioms RandomTree.Core.bag_resources
#print axioms RandomTree.Core.profile_resources

-- JointRows.lean
#print axioms RandomTree.Joint.Params.rows
#print axioms RandomTree.Joint.jointRows
#print axioms RandomTree.Joint.intervalWeights

-- JointSupport.lean
#print axioms RandomTree.Joint.zero_slice
#print axioms RandomTree.Joint.zero_term
#print axioms RandomTree.Joint.realized
#print axioms RandomTree.Joint.Params.support
#print axioms RandomTree.Joint.Params.window_size
#print axioms RandomTree.Joint.Params.atom
#print axioms RandomTree.Joint.Params.localPart

-- LabelComparisons.lean
#print axioms RandomTree.Supply.Size.ordered
#print axioms RandomTree.Supply.Size.labels

-- LabelGeometry.lean
#print axioms RandomTree.Joint.Params.unit
#print axioms RandomTree.Joint.Params.slope
#print axioms RandomTree.Joint.Params.hits
#print axioms RandomTree.Joint.Params.scaled
#print axioms RandomTree.Joint.Params.clipped

-- LabelLoads.lean
#print axioms RandomTree.Shear.row_bound
#print axioms RandomTree.Shear.RoleLoad.bound
#print axioms RandomTree.Shear.positions_bound

-- LabelMarginal.lean
#print axioms RandomTree.Joint.Valid.twin_label
#print axioms RandomTree.Joint.label_miss
#print axioms RandomTree.Joint.Params.label_price
#print axioms RandomTree.Joint.Params.label_term
#print axioms RandomTree.Joint.Params.label_row
#print axioms RandomTree.Joint.Params.label_role
#print axioms RandomTree.Joint.Params.labels

-- LabelRates.lean
#print axioms RandomTree.Supply.Box.Pieces.plain_cost
#print axioms RandomTree.Supply.Box.Pieces.plain_empty
#print axioms RandomTree.Supply.Box.Pieces.star_pos

-- LatticeWindows.lean
#print axioms RandomTree.Supply.Box.coversAt_iff
#print axioms RandomTree.Supply.Box.mult_upper
#print axioms RandomTree.Supply.Box.mult_eq
#print axioms RandomTree.Supply.Box.avgOff_mono
#print axioms RandomTree.Supply.Box.avgOff_const
#print axioms RandomTree.Supply.Box.avgOff_sum
#print axioms RandomTree.Supply.Box.strip_sum
#print axioms RandomTree.Supply.Box.strip_upper
#print axioms RandomTree.Supply.Box.strip_exact

-- Layout.lean
#print axioms RandomTree.Prune.Layout.core_start
#print axioms RandomTree.Prune.Layout.distance
#print axioms RandomTree.Prune.Layout.free_far
#print axioms RandomTree.Prune.Layout.star_far

-- Leaves.lean
#print axioms RandomTree.hits_iff
#print axioms RandomTree.covers_iff
#print axioms RandomTree.putBack_other
#print axioms RandomTree.putBack_bijective
#print axioms RandomTree.reflected_distance
#print axioms RandomTree.reflect_hits
#print axioms RandomTree.restore

-- LegalCube.lean
#print axioms RandomTree.Screen.flip_dist
#print axioms RandomTree.Screen.good3.swap
#print axioms RandomTree.Screen.diff_domain
#print axioms RandomTree.Screen.cube_iff
#print axioms RandomTree.Screen.alternatives

-- LengthLinks.lean
#print axioms RandomTree.Reserve.bridge_samples
#print axioms RandomTree.Reserve.shift_samples
#print axioms RandomTree.Reserve.private_samples

-- LevelCapacity.lean
#print axioms RandomTree.Supply.Box.Levels.one_overlap
#print axioms RandomTree.Supply.Box.Levels.average
#print axioms RandomTree.Supply.Box.Pieces.level_pos
#print axioms RandomTree.Supply.Box.Pieces.star_side
#print axioms RandomTree.Supply.Box.Pieces.forest_side
#print axioms RandomTree.Supply.Box.Pieces.twice_star
#print axioms RandomTree.Supply.Box.Pieces.level_diffs
#print axioms RandomTree.Supply.Box.Pieces.level_nn

-- LevelWindows.lean
#print axioms RandomTree.Supply.Box.outside
#print axioms RandomTree.Supply.Box.bad_size
#print axioms RandomTree.Supply.Box.from_outside
#print axioms RandomTree.Supply.Box.Pieces.level_lower
#print axioms RandomTree.Supply.Box.Pieces.level_interval
#print axioms RandomTree.Supply.Box.Pieces.mix_interval

-- LinkCounts.lean
#print axioms RandomTree.Supply.links.reverse
#print axioms RandomTree.Supply.count_links
#print axioms RandomTree.Supply.Size.enough
#print axioms RandomTree.Supply.choose_many

-- ListCentres.lean
#print axioms RandomTree.Supply.central_facts
#print axioms RandomTree.Supply.Size.centre
#print axioms RandomTree.Supply.Size.centres

-- ListRisk.lean
#print axioms RandomTree.Supply.Risk.weaken
#print axioms RandomTree.Supply.Risk.trivial
#print axioms RandomTree.Supply.Risk.both
#print axioms RandomTree.Supply.Risk.all
#print axioms RandomTree.Supply.Size.qle
#print axioms RandomTree.Supply.Size.mpos
#print axioms RandomTree.Supply.Size.N

-- ListSupply.lean
#print axioms RandomTree.Supply.eventual_size
#print axioms RandomTree.Supply.failure_limit

-- Lists.lean
#print axioms RandomTree.Prune.rich_of_accurate
#print axioms RandomTree.Prune.rich_failure
#print axioms RandomTree.Prune.rich_bound_limit
#print axioms RandomTree.Prune.rich_limit

-- LocalLoads.lean
#print axioms RandomTree.Placement.query_load
#print axioms RandomTree.Placement.query_forecast
#print axioms RandomTree.Placement.local_of_transfer
#print axioms RandomTree.Placement.local_loads

-- LocalPairs.lean
#print axioms RandomTree.Placement.nearEnds_size
#print axioms RandomTree.Placement.pair_local
#print axioms RandomTree.Placement.shared_local

-- Marked.lean
#print axioms RandomTree.Prune.two_neighbors

-- Matching.lean
#print axioms RandomTree.Rounding.augmented_load
#print axioms RandomTree.Rounding.augmented_pair
#print axioms RandomTree.Rounding.Packing.saturate
#print axioms RandomTree.Rounding.real_matching
#print axioms RandomTree.Rounding.real_score
#print axioms RandomTree.Rounding.simultaneous

-- MatchingCounts.lean
#print axioms RandomTree.Supply.Chosen.parent_rule
#print axioms RandomTree.Supply.Chosen.protected_lengths
#print axioms RandomTree.Supply.Chosen.free_count
#print axioms RandomTree.Supply.Chosen.vertex_count
#print axioms RandomTree.Supply.Chosen.edge_count
#print axioms RandomTree.Supply.Chosen.high_count

-- Middle.lean
#print axioms RandomTree.Prune.middle_size
#print axioms RandomTree.Prune.midpoint
#print axioms RandomTree.Prune.clean_size
#print axioms RandomTree.Prune.accepted_clean
#print axioms RandomTree.Prune.reserve_score

-- MiddleEstimate.lean
#print axioms RandomTree.Prune.query_bound
#print axioms RandomTree.Prune.reserve_exposure
#print axioms RandomTree.Prune.rate_pos
#print axioms RandomTree.Prune.reserve_mean
#print axioms RandomTree.Prune.decode_size
#print axioms RandomTree.Prune.coded

-- MissingSlots.lean
#print axioms RandomTree.Supply.domain_live
#print axioms RandomTree.Supply.miss_injective
#print axioms RandomTree.Supply.miss_limits
#print axioms RandomTree.Supply.reserve_data

-- Mixture.lean
#print axioms RandomTree.Supply.Box.freq_le
#print axioms RandomTree.Supply.Box.le_freq
#print axioms RandomTree.Supply.Box.Pieces.cpos
#print axioms RandomTree.Supply.Box.Pieces.decomp
#print axioms RandomTree.Supply.Box.Pieces.mixture_eq

-- MixtureMass.lean
#print axioms RandomTree.Supply.Box.plain_positive
#print axioms RandomTree.Supply.Box.Pieces.left_value
#print axioms RandomTree.Supply.Box.Pieces.lower_mass
#print axioms RandomTree.Supply.Box.Pieces.level_counts
#print axioms RandomTree.Supply.Box.Pieces.right_token
#print axioms RandomTree.Supply.Box.Pieces.level_token

-- Nominal.lean
#print axioms RandomTree.Placement.summed_div
#print axioms RandomTree.Placement.mult_pos
#print axioms RandomTree.Placement.nominal_eq
#print axioms RandomTree.Placement.raw_total
#print axioms RandomTree.Placement.nominal_total
#print axioms RandomTree.Placement.Marginals.scale
#print axioms RandomTree.Placement.Marginals.upper
#print axioms RandomTree.Placement.Marginals.rare
#print axioms RandomTree.Placement.Marginals.deficit
#print axioms RandomTree.Placement.Marginals.uniform

-- Normalization.lean

-- NumericalSlots.lean
#print axioms RandomTree.Supply.lab_val
#print axioms RandomTree.Supply.lab_same
#print axioms RandomTree.Supply.at_site
#print axioms RandomTree.Supply.at_diff
#print axioms RandomTree.Supply.valid_site
#print axioms RandomTree.Supply.valid_diff
#print axioms RandomTree.Supply.thin.site
#print axioms RandomTree.Supply.thin.diff
#print axioms RandomTree.Supply.thin.num

-- Objectives.lean
#print axioms RandomTree.Rounding.target_range
#print axioms RandomTree.Rounding.target_deriv
#print axioms RandomTree.Rounding.scalar_absorb
#print axioms RandomTree.Rounding.Bounds.goal_linear
#print axioms RandomTree.Rounding.Bounds.goal_var
#print axioms RandomTree.Rounding.objective_drift
#print axioms RandomTree.Rounding.objectives_drift

-- Offset.lean
#print axioms RandomTree.Screen.linear_adjustment
#print axioms RandomTree.Screen.difference_bounds

-- OneSlot.lean
#print axioms RandomTree.Placement.marginal_bound

-- OpenBands.lean
#print axioms RandomTree.Supply.Box.prefix_holes
#print axioms RandomTree.Supply.Box.Geometry.safe
#print axioms RandomTree.Supply.Box.Geometry.safe_center
#print axioms RandomTree.Supply.Box.Geometry.safe_leaf

-- Packets.lean
#print axioms RandomTree.Reserve.chosen_sub
#print axioms RandomTree.Reserve.chosen_disjoint
#print axioms RandomTree.Reserve.packet_score
#print axioms RandomTree.Reserve.packet_mean
#print axioms RandomTree.Reserve.packet_cost
#print axioms RandomTree.Reserve.packet_bound
#print axioms RandomTree.Reserve.thin_family

-- PairDraw.lean
#print axioms RandomTree.Prune.Periodic.Pairs.exposure_le
#print axioms RandomTree.Prune.Periodic.Pairs.mean
#print axioms RandomTree.Prune.Periodic.Pairs.survive
#print axioms RandomTree.Prune.Periodic.spare_failure
#print axioms RandomTree.Prune.Periodic.spare_limit

-- PairGeometry.lean
#print axioms RandomTree.Supply.aligned
#print axioms RandomTree.Supply.valid_labelTest
#print axioms RandomTree.Supply.pair_from_labels

-- Pairs.lean
#print axioms RandomTree.Placement.oriented
#print axioms RandomTree.Placement.decode
#print axioms RandomTree.Placement.pair_bound
#print axioms RandomTree.Placement.shared_bound

-- Palette.lean
#print axioms RandomTree.Placement.draw_inj
#print axioms RandomTree.Placement.entry_range
#print axioms RandomTree.Placement.entry_tint
#print axioms RandomTree.Placement.paths_iff
#print axioms RandomTree.Placement.query_entry
#print axioms RandomTree.Placement.query_supported
#print axioms RandomTree.Placement.query_total
#print axioms RandomTree.Placement.query_sum

-- ParentUpper.lean
#print axioms RandomTree.Supply.parents_bound
#print axioms RandomTree.Supply.parents_after
#print axioms RandomTree.Supply.Size.upper_parents

-- PathEstimate.lean
#print axioms RandomTree.Placement.squares
#print axioms RandomTree.Placement.total_cost

-- PathFamily.lean
#print axioms RandomTree.Placement.legal
#print axioms RandomTree.Placement.path_bag_eq
#print axioms RandomTree.Placement.tiled_path
#print axioms RandomTree.Placement.path_size
#print axioms RandomTree.Placement.path_profile
#print axioms RandomTree.Placement.within_card
#print axioms RandomTree.Placement.side_size
#print axioms RandomTree.Placement.block_profile
#print axioms RandomTree.Placement.at_draw
#print axioms RandomTree.Placement.block_pair

-- PathPacking.lean
#print axioms RandomTree.Placement.packed
#print axioms RandomTree.Placement.remaining_balance

-- Patterns.lean
#print axioms RandomTree.Colour.mean_sum
#print axioms RandomTree.Colour.mean_hit
#print axioms RandomTree.Colour.mean_score
#print axioms RandomTree.Colour.hit_change
#print axioms RandomTree.Colour.changes_score
#print axioms RandomTree.Colour.edits

-- PendantChecks.lean
#print axioms Pendant.Table.local_bounds
#print axioms Pendant.Table.local_distinct
#print axioms Pendant.Table.slots
#print axioms Pendant.Table.distinct_tips
#print axioms Pendant.Table.centre_residue
#print axioms Pendant.Table.overlap
#print axioms Pendant.Table.avoids
#print axioms Pendant.Table.centre_inj
#print axioms Pendant.Table.first_tip
#print axioms Pendant.Table.unique_extension
#print axioms Pendant.Table.free_bounds
#print axioms Pendant.Table.free_exact
#print axioms Pendant.Table.sums
#print axioms Pendant.Table.length_formula
#print axioms Pendant.Table.all_offsets
#print axioms Pendant.Table.unique_offset
#print axioms Pendant.Table.inside_block
#print axioms Pendant.Table.label_range
#print axioms Pendant.Table.label_inj
#print axioms Pendant.Table.initial_disjoint

-- Perfect.lean
#print axioms RandomTree.Fractional.round_perfect
#print axioms RandomTree.Placement.RepairData.perfect

-- PieceLaws.lean
#print axioms RandomTree.Supply.Box.Pieces.card
#print axioms RandomTree.Supply.Box.Pieces.avail
#print axioms RandomTree.Supply.Box.Pieces.core
#print axioms RandomTree.Supply.Box.Pieces.apart
#print axioms RandomTree.Supply.Box.Pieces.token_inj
#print axioms RandomTree.Supply.Box.Pieces.atoms
#print axioms RandomTree.Supply.Box.Pieces.avoid
#print axioms RandomTree.Supply.Box.Pieces.legal

-- PieceLayout.lean
#print axioms RandomTree.Supply.Box.pieces_exist
#print axioms RandomTree.Supply.Box.aux_card
#print axioms RandomTree.Supply.Box.aux_site
#print axioms RandomTree.Supply.Box.Pieces.not_tip
#print axioms RandomTree.Supply.Box.Pieces.star_size
#print axioms RandomTree.Supply.Box.Pieces.near
#print axioms RandomTree.Supply.Box.Pieces.no_parent
#print axioms RandomTree.Supply.Box.Pieces.inner
#print axioms RandomTree.Supply.Box.Pieces.star_edges
#print axioms RandomTree.Supply.Box.Pieces.sep_aux
#print axioms RandomTree.Supply.Box.Pieces.sep_cross

-- Pieces.lean
#print axioms RandomTree.Prune.Piece.Apart.edge_union
#print axioms RandomTree.Prune.Piece.inject_pair
#print axioms RandomTree.Prune.Piece.Apart.join

-- Pipeline.lean
#print axioms RandomTree.Prune.prob_split

-- PlaceStars.lean
#print axioms RandomTree.Prune.far_apart
#print axioms RandomTree.Prune.StarList.at_site
#print axioms RandomTree.Prune.StarList.install

-- PolyaHits.lean
#print axioms RandomTree.Shapes.Species.hit_pos
#print axioms RandomTree.Shapes.Species.hit_bound
#print axioms RandomTree.Shapes.Species.hit_strict
#print axioms RandomTree.Shapes.Species.hit_root
#print axioms RandomTree.Shapes.Species.hit_summable

-- PolyaHitsBound.lean
#print axioms RandomTree.Shapes.perturbed_radius
#print axioms RandomTree.Shapes.ratio_error

-- PolyaIdentities.lean
#print axioms RandomTree.Shapes.multW_mul
#print axioms RandomTree.Shapes.multW_pow
#print axioms RandomTree.Shapes.Species.root_weight
#print axioms RandomTree.Shapes.Species.box_upper
#print axioms RandomTree.Shapes.Species.box_lower
#print axioms RandomTree.Shapes.Species.box_cofinal

-- PolyaProduct.lean
#print axioms RandomTree.Shapes.multW_nonneg
#print axioms RandomTree.Shapes.multW_hasSum
#print axioms RandomTree.Shapes.multW_lower
#print axioms RandomTree.Shapes.multW_upper

-- PolyaRatio.lean
#print axioms RandomTree.Shapes.product_ratio
#print axioms RandomTree.Shapes.multW_summable

-- PolyaStability.lean
#print axioms RandomTree.Shapes.Species.weighted_product_bound
#print axioms RandomTree.Shapes.Species.test_exists
#print axioms RandomTree.Shapes.Species.finite_test
#print axioms RandomTree.Shapes.Species.stability

-- PoolCount.lean
#print axioms RandomTree.Supply.arms_spec
#print axioms RandomTree.Supply.pair_count
#print axioms RandomTree.Supply.Size.remaining
#print axioms RandomTree.Supply.Size.byLabel

-- PoolOverlap.lean
#print axioms RandomTree.Supply.rn
#print axioms RandomTree.Supply.projection
#print axioms RandomTree.Supply.density_pos
#print axioms RandomTree.Supply.Size.nearby
#print axioms RandomTree.Supply.Size.overlap_term
#print axioms RandomTree.Supply.Size.overlap

-- PoolPaths.lean
#print axioms RandomTree.Supply.mem_block
#print axioms RandomTree.Supply.make_path
#print axioms RandomTree.Supply.ordinary_path
#print axioms RandomTree.Supply.fam_spec
#print axioms RandomTree.Supply.through
#print axioms RandomTree.Supply.other

-- PoolSupply.lean
#print axioms RandomTree.Supply.Size.parents

-- Pools.lean
#print axioms RandomTree.Placement.draw_total
#print axioms RandomTree.Placement.draw_load
#print axioms RandomTree.Placement.freq_nn
#print axioms RandomTree.Placement.freq_zero
#print axioms RandomTree.Placement.Pools.extra_eq
#print axioms RandomTree.Placement.Pools.rare_exact
#print axioms RandomTree.Placement.Pools.regular
#print axioms RandomTree.Placement.Pools.rare_total

-- Populate.lean
#print axioms RandomTree.Reserve.Stock.populate
#print axioms RandomTree.Reserve.Stock.fixed_part
#print axioms RandomTree.Reserve.within_image
#print axioms RandomTree.Reserve.Stock.one_part

-- PositionLinks.lean
#print axioms RandomTree.Reserve.reflection
#print axioms RandomTree.Reserve.link_samples

-- PositionLoss.lean
#print axioms RandomTree.Supply.FirstBounds.spent_pos
#print axioms RandomTree.Supply.FirstBounds.position_total
#print axioms RandomTree.Supply.FirstBounds.excess_cost
#print axioms RandomTree.Supply.FirstBounds.position_error
#print axioms RandomTree.Supply.FirstBounds.ends_kept

-- Potential.lean
#print axioms RandomTree.Rounding.allowance_pos
#print axioms RandomTree.Rounding.potential_nn
#print axioms RandomTree.Rounding.start_weight
#print axioms RandomTree.Rounding.potential_start
#print axioms RandomTree.Rounding.potential_end
#print axioms RandomTree.Rounding.potential_drift
#print axioms RandomTree.Rounding.saturated

-- Prefix.lean
#print axioms RandomTree.Prune.Periodic.start_extreme
#print axioms RandomTree.Prune.Periodic.top_range
#print axioms RandomTree.Prune.Periodic.gap_range
#print axioms RandomTree.Prune.Periodic.prefix_at

-- Profiles.lean
#print axioms RandomTree.bag_apply
#print axioms RandomTree.bag_of_disjoint
#print axioms RandomTree.group_profile
#print axioms RandomTree.bag_groups
#print axioms RandomTree.profile_bag
#print axioms RandomTree.one_profile
#print axioms RandomTree.Tiled.shape
#print axioms RandomTree.Tiled.balance

-- Protected.lean

-- Prune.lean
#print axioms RandomTree.Prune.propagate
#print axioms RandomTree.Prune.leaf_unique
#print axioms RandomTree.Prune.degree_le_of_closed
#print axioms RandomTree.Prune.lift
#print axioms RandomTree.Prune.degree_remove
#print axioms RandomTree.Prune.tree_remove

-- Quantitative.lean
#print axioms RandomTree.Placement.Counts.perfect

-- RareProjection.lean
#print axioms RandomTree.Supply.rare
#print axioms RandomTree.Supply.rare_data
#print axioms RandomTree.Supply.label_projection
#print axioms RandomTree.Supply.projection_at_pos
#print axioms RandomTree.Supply.projection_away

-- RateChoice.lean
#print axioms RandomTree.Supply.Box.choose_rates
#print axioms RandomTree.Supply.Box.eventually_scaled
#print axioms RandomTree.Supply.Box.order_pos
#print axioms RandomTree.Supply.Box.order_eq
#print axioms RandomTree.Supply.Box.order_div

-- RateCost.lean
#print axioms RandomTree.Supply.Box.Rates.atoms
#print axioms RandomTree.Supply.Box.Rates.expense
#print axioms RandomTree.Supply.Box.Rates.pair_room
#print axioms RandomTree.Supply.Box.Rates.divide
#print axioms RandomTree.Supply.Box.Rounded.free

-- RateFloor.lean
#print axioms RandomTree.Supply.Box.Rates.rounded

-- RateLimits.lean
#print axioms RandomTree.Supply.Box.Space.bound
#print axioms RandomTree.Supply.Box.Rates.limits

-- RateSpace.lean
#print axioms RandomTree.Supply.Box.Rates.space
#print axioms RandomTree.Supply.Box.step_size
#print axioms RandomTree.Supply.Box.step_sep
#print axioms RandomTree.Supply.Box.Rates.slack

-- Rates.lean
#print axioms RandomTree.Rounding.Bounds.span
#print axioms RandomTree.Rounding.weight_nonneg
#print axioms RandomTree.Rounding.weight_le
#print axioms RandomTree.Rounding.load_dom
#print axioms RandomTree.Rounding.Bounds.at_time
#print axioms RandomTree.Rounding.tracks_dev
#print axioms RandomTree.Rounding.Bounds.skew
#print axioms RandomTree.Rounding.Bounds.loss
#print axioms RandomTree.Rounding.Bounds.local_sq

-- RawHits.lean
#print axioms RandomTree.Joint.Params.raw_sum
#print axioms RandomTree.Joint.Params.parent_eq
#print axioms RandomTree.Joint.Params.pos_eq
#print axioms RandomTree.Joint.Params.diff_eq

-- Realization.lean
#print axioms RandomTree.Prune.Layout.active_sub

-- Reflected.lean
#print axioms RandomTree.Joint.Valid.depth_pick
#print axioms RandomTree.Joint.Valid.unique
#print axioms RandomTree.Joint.Valid.recover
#print axioms RandomTree.Joint.Valid.dists
#print axioms RandomTree.Joint.Valid.good
#print axioms RandomTree.Joint.Valid.decode
#print axioms RandomTree.Joint.Valid.depths

-- Reflection.lean
#print axioms RandomTree.Placement.reflect_symm
#print axioms RandomTree.Placement.reflect_unique
#print axioms RandomTree.Placement.reflect_bag
#print axioms RandomTree.Placement.incidence_bag
#print axioms RandomTree.Placement.reflect_incidence

-- RegionCounts.lean
#print axioms RandomTree.Shapes.Species.Coding.visit_bound

-- RegionDegrees.lean
#print axioms RandomTree.Shapes.Species.child_edge
#print axioms RandomTree.Shapes.Species.child_below
#print axioms RandomTree.Shapes.Species.Coding.kid_vertex
#print axioms RandomTree.Shapes.Species.Coding.kids_le_degree
#print axioms RandomTree.Shapes.Species.neighbours_sub
#print axioms RandomTree.Shapes.Species.Coding.degree_eq
#print axioms RandomTree.Shapes.Species.Coding.degree_le
#print axioms RandomTree.Shapes.Species.Coding.degree_size
#print axioms RandomTree.Shapes.Species.flower_size
#print axioms RandomTree.Shapes.Species.flower_children
#print axioms RandomTree.Shapes.Species.Coding.flower_prop

-- RegionFringe.lean
#print axioms RandomTree.Shapes.Species.mem_outside
#print axioms RandomTree.Shapes.Species.outside_lower
#print axioms RandomTree.Shapes.Species.outside_deep
#print axioms RandomTree.Shapes.Species.Coding.few_children
#print axioms RandomTree.Shapes.Species.Coding.outside_boundary
#print axioms RandomTree.Shapes.Species.Coding.outside_small
#print axioms RandomTree.Shapes.Species.Coding.make_region

-- RegionRank.lean
#print axioms RandomTree.Shapes.Species.Coding.hits_count
#print axioms RandomTree.Shapes.Species.root_depth
#print axioms RandomTree.Shapes.Species.depth_step
#print axioms RandomTree.Shapes.Species.child_depth_eq
#print axioms RandomTree.Shapes.Species.depth_near
#print axioms RandomTree.Shapes.Species.Coding.child_size
#print axioms RandomTree.Shapes.Species.Coding.le_size
#print axioms RandomTree.Shapes.Species.Coding.equal_size
#print axioms RandomTree.Shapes.Species.comparable_below
#print axioms RandomTree.Shapes.Species.Coding.equal_roots

-- RegionSites.lean
#print axioms RandomTree.Shapes.Species.Coding.find_centre
#print axioms RandomTree.Shapes.Species.Coding.site_pool
#print axioms RandomTree.Shapes.Species.region_sites

-- RequestBound.lean
#print axioms RandomTree.Supply.Requests.edit
#print axioms RandomTree.Supply.Requests.reliable
#print axioms RandomTree.Supply.Requests.plenty

-- Requests.lean
#print axioms RandomTree.Supply.thin_empty
#print axioms RandomTree.Supply.thin.insert
#print axioms RandomTree.Supply.Requests.bound
#print axioms RandomTree.Supply.Requests.zero
#print axioms RandomTree.Supply.Requests.forecast
#print axioms RandomTree.Supply.Requests.survivors

-- Reserve.lean
#print axioms RandomTree.Reserve.universal_reserve

-- ReserveBalance.lean
#print axioms RandomTree.Reserve.Sizes.omissions
#print axioms RandomTree.Reserve.balanced_sdiff
#print axioms RandomTree.Reserve.Installed.disjoint
#print axioms RandomTree.Reserve.Installed.equation
#print axioms RandomTree.Reserve.Installed.balance

-- ReserveCost.lean
#print axioms RandomTree.Supply.finish_tiling
#print axioms RandomTree.Supply.reserve_cost

-- ReserveLemma.lean
#print axioms RandomTree.Reserve.measured.total
#print axioms RandomTree.Reserve.Setup.choose
#print axioms RandomTree.Reserve.Setup.Thin.limits
#print axioms RandomTree.Reserve.Setup.Thin.sub

-- Restriction.lean
#print axioms RandomTree.Placement.actual_law

-- Reweight.lean
#print axioms RandomTree.Restricted.Model.probability
#print axioms RandomTree.Restricted.Model.bounds
#print axioms RandomTree.Restricted.Model.expected
#print axioms RandomTree.Restricted.Model.load
#print axioms RandomTree.Restricted.Model.one_forecast
#print axioms RandomTree.Restricted.Model.slack
#print axioms RandomTree.Restricted.restrict_and_round

-- Robust.lean
#print axioms RandomTree.Reserve.back_sum
#print axioms RandomTree.Reserve.robust
#print axioms RandomTree.Reserve.reserve_graph

-- Room.lean
#print axioms RandomTree.Prune.reciprocal_count

-- Rooted.lean
#print axioms RandomTree.Prune.rooted
#print axioms RandomTree.Prune.Rooted.first
#print axioms RandomTree.Prune.Rooted.next
#print axioms RandomTree.Prune.Rooted.bound
#print axioms RandomTree.Prune.Rooted.last

-- Rounding.lean
#print axioms RandomTree.Rounding.error_bound
#print axioms RandomTree.Rounding.Packing.total
#print axioms RandomTree.Rounding.round

-- Rows.lean
#print axioms RandomTree.Screen.Rows.sheared
#print axioms RandomTree.Screen.JointRows.moving

-- SampleEdges.lean
#print axioms RandomTree.Joint.Params.edges_value
#print axioms RandomTree.Joint.Params.edges_avg
#print axioms RandomTree.Joint.Params.first_edge
#print axioms RandomTree.Joint.Params.part_edges

-- SampleMass.lean
#print axioms RandomTree.Joint.loss_bound
#print axioms RandomTree.Joint.Params.cap_loss
#print axioms RandomTree.Joint.Params.tail_loss
#print axioms RandomTree.Joint.Params.input_mass
#print axioms RandomTree.Joint.Params.mass

-- Sampler.lean
#print axioms RandomTree.Joint.avg_mono
#print axioms RandomTree.Joint.avg_const
#print axioms RandomTree.Joint.avg_le
#print axioms RandomTree.Joint.avg_single
#print axioms RandomTree.Joint.avg_eval
#print axioms RandomTree.Joint.hit_nn
#print axioms RandomTree.Joint.hit_le
#print axioms RandomTree.Joint.part_eval
#print axioms RandomTree.Joint.evaluate
#print axioms RandomTree.Joint.Params.nn

-- Scaffold.lean
#print axioms RandomTree.Joint.self_tile
#print axioms RandomTree.Joint.constant_start
#print axioms RandomTree.Joint.in_tile
#print axioms RandomTree.Joint.tile_card
#print axioms RandomTree.Joint.eventual_params

-- ScaleBlocks.lean
#print axioms RandomTree.Joint.Params.kpos
#print axioms RandomTree.Joint.Params.mpos
#print axioms RandomTree.Joint.Params.one
#print axioms RandomTree.Joint.Params.le
#print axioms RandomTree.Joint.Params.sigma
#print axioms RandomTree.Joint.Params.tau
#print axioms RandomTree.Joint.Params.large
#print axioms RandomTree.Joint.Params.larger
#print axioms RandomTree.Joint.Params.width_pos
#print axioms RandomTree.Joint.Params.bounds
#print axioms RandomTree.Joint.Params.cell
#print axioms RandomTree.Joint.Params.shift_range
#print axioms RandomTree.Joint.Params.block_estimate

-- Scales.lean
#print axioms RandomTree.Reserve.small_share
#print axioms RandomTree.Reserve.Share.scales
#print axioms RandomTree.Reserve.large
#print axioms RandomTree.Reserve.floor_rate
#print axioms RandomTree.Reserve.Scale.rounding

-- Selection.lean
#print axioms RandomTree.Prune.Separated.mono

-- Separation.lean

-- Separator.lean
#print axioms RandomTree.Prune.Small.mono

-- ShapeAssembly.lean

-- ShapeBranch.lean

-- ShapeBudget.lean
#print axioms RandomTree.Shapes.costs
#print axioms RandomTree.Shapes.spend
#print axioms RandomTree.Shapes.retained
#print axioms RandomTree.Shapes.funds

-- ShapeCounting.lean
#print axioms RandomTree.Shapes.shape_eq
#print axioms RandomTree.Shapes.exceptions_le
#print axioms RandomTree.Shapes.rooted_le

-- ShapeCriterion.lean
#print axioms RandomTree.Shapes.numbers

-- ShapeFinish.lean
#print axioms RandomTree.Shapes.whole_parts
#print axioms RandomTree.Shapes.whole_chosen
#print axioms RandomTree.Shapes.next_order
#print axioms RandomTree.Shapes.ready_limit

-- ShapeLayout.lean
#print axioms RandomTree.Shapes.make_layout

-- ShapeOrder.lean
#print axioms RandomTree.Shapes.order
#print axioms RandomTree.Shapes.edge_loss
#print axioms RandomTree.Shapes.local_zone

-- ShapePositive.lean
#print axioms RandomTree.Shapes.good_iff
#print axioms RandomTree.Shapes.good_pull
#print axioms RandomTree.Shapes.good_iso
#print axioms RandomTree.Shapes.mem_goodShapes
#print axioms RandomTree.Shapes.partition

-- ShapePrune.lean
#print axioms RandomTree.Shapes.Species.bad_sum

-- ShapePruneChildren.lean
#print axioms RandomTree.Shapes.Species.bad_step

-- ShapePruneDefs.lean

-- ShapeSpecies.lean
#print axioms RandomTree.Shapes.Species.mem_level
#print axioms RandomTree.Shapes.Species.pos
#print axioms RandomTree.Shapes.Species.root_kids
#print axioms RandomTree.Shapes.Species.kids_root
#print axioms RandomTree.Shapes.Species.root_size
#print axioms RandomTree.Shapes.Species.smaller

-- ShapeStats.lean
#print axioms RandomTree.Shapes.Species.fold_eq
#print axioms RandomTree.Shapes.Species.hits_eq
#print axioms RandomTree.Shapes.Species.span_eq
#print axioms RandomTree.Shapes.Species.bare_eq

-- Shear.lean
#print axioms RandomTree.Shear.affine_remainder
#print axioms RandomTree.Shear.envelope_upper

-- Sheared.lean
#print axioms RandomTree.Screen.raw_add
#print axioms RandomTree.Screen.Sheared.combine
#print axioms RandomTree.Screen.flat_range
#print axioms RandomTree.Screen.MovingWeights.interval

-- SmallEdits.lean
#print axioms RandomTree.Supply.tol_pos
#print axioms RandomTree.Supply.tol_bounds
#print axioms RandomTree.Supply.tol_range
#print axioms RandomTree.Supply.Close.allowed
#print axioms RandomTree.Supply.repaint
#print axioms RandomTree.Supply.Close.remove

-- SpanGap.lean
#print axioms RandomTree.Shapes.Species.choose_tilt

-- SpanTail.lean
#print axioms RandomTree.Shapes.Species.finite_stop

-- SpanWeights.lean
#print axioms RandomTree.Shapes.Species.wt_lift
#print axioms RandomTree.Shapes.Species.lift_le
#print axioms RandomTree.Shapes.Species.span_le
#print axioms RandomTree.Shapes.Species.delay_le
#print axioms RandomTree.Shapes.Species.span_small
#print axioms RandomTree.Shapes.Species.wt_nonneg
#print axioms RandomTree.Shapes.Species.wt_bound
#print axioms RandomTree.Shapes.Species.wt_small
#print axioms RandomTree.Shapes.Species.lift_sum
#print axioms RandomTree.Shapes.Species.delay_sum

-- SplitCatalogue.lean
#print axioms RandomTree.Supply.Split.avoids
#print axioms RandomTree.Supply.Split.copies_avoid
#print axioms RandomTree.Supply.Split.same_request
#print axioms RandomTree.Supply.Split.diff_request
#print axioms RandomTree.Supply.Split.share_cost

-- SplitMass.lean
#print axioms RandomTree.Supply.Split.cap_eq
#print axioms RandomTree.Supply.Split.cap_pos
#print axioms RandomTree.Supply.Split.fraction_sum
#print axioms RandomTree.Supply.Split.sum_weights
#print axioms RandomTree.Supply.Split.part_pos
#print axioms RandomTree.Supply.Split.share_high
#print axioms RandomTree.Supply.Split.share_low
#print axioms RandomTree.Supply.Split.preserved
#print axioms RandomTree.Supply.Split.pairs

-- SplitModel.lean
#print axioms RandomTree.Supply.Split.Aggregate.model
#print axioms RandomTree.Supply.Split.Plan.lift_lower

-- Spreading.lean
#print axioms RandomTree.Fractional.Spread.increase
#print axioms RandomTree.Fractional.Spread.excess_eq
#print axioms RandomTree.Fractional.Spread.exact_outside
#print axioms RandomTree.Fractional.Spread.bound
#print axioms RandomTree.Fractional.Spread.excess_mass
#print axioms RandomTree.Fractional.repair_mass

-- Star.lean
#print axioms RandomTree.Prune.far_neighbor
#print axioms RandomTree.Prune.named_embedding
#print axioms RandomTree.Prune.star_at

-- StarGrid.lean
#print axioms RandomTree.Supply.Box.across
#print axioms RandomTree.Supply.Box.star_dist
#print axioms RandomTree.Supply.Box.factor_range
#print axioms RandomTree.Supply.Box.factor_eq
#print axioms RandomTree.Supply.Box.star_formula
#print axioms RandomTree.Supply.Box.star_sum
#print axioms RandomTree.Supply.Box.star_cap
#print axioms RandomTree.Supply.Box.star_zero
#print axioms RandomTree.Supply.Box.star_exact

-- StarLabel.lean
#print axioms RandomTree.Supply.Box.ends_eq
#print axioms RandomTree.Supply.Box.center_atom
#print axioms RandomTree.Supply.Box.leaf_atom
#print axioms RandomTree.Supply.Box.starL_zero
#print axioms RandomTree.Supply.Box.center_total
#print axioms RandomTree.Supply.Box.leaf_total
#print axioms RandomTree.Supply.Box.starL_cap

-- StarList.lean
#print axioms RandomTree.Prune.StarList.owner_mem
#print axioms RandomTree.Prune.StarList.no_joint
#print axioms RandomTree.Prune.StarList.not_leaf
#print axioms RandomTree.Prune.StarList.gap_inj
#print axioms RandomTree.Prune.StarList.leaf_owner
#print axioms RandomTree.Prune.StarList.label_owner
#print axioms RandomTree.Prune.StarList.lens_owner
#print axioms RandomTree.Prune.StarList.gap_mem
#print axioms RandomTree.Prune.StarList.label_apart
#print axioms RandomTree.Prune.StarList.lens_apart

-- StarOffsets.lean
#print axioms RandomTree.Supply.Box.residue_mem
#print axioms RandomTree.Supply.Box.sparse_size
#print axioms RandomTree.Supply.Box.Width.pos
#print axioms RandomTree.Supply.Box.Width.count
#print axioms RandomTree.Supply.Box.Width.enough
#print axioms RandomTree.Supply.Box.Width.nonempty
#print axioms RandomTree.Supply.Box.center_slot
#print axioms RandomTree.Supply.Box.grid_mem
#print axioms RandomTree.Supply.Box.center_bounds
#print axioms RandomTree.Supply.Box.leaf_bounds

-- Start.lean
#print axioms RandomTree.Prune.other
#print axioms RandomTree.Prune.in_lengths
#print axioms RandomTree.Prune.start_of_cover
#print axioms RandomTree.Prune.small5

-- StartMatching.lean
#print axioms RandomTree.Prune.fixed_part
#print axioms RandomTree.Prune.FixedPart.inside
#print axioms RandomTree.Prune.FixedPart.active
#print axioms RandomTree.Prune.FixedPart.available_active
#print axioms RandomTree.Prune.FixedPart.apart

-- Stock.lean
#print axioms RandomTree.Reserve.job_samples
#print axioms RandomTree.Reserve.stock_of_jobs
#print axioms RandomTree.Reserve.stock_bound

-- Switches.lean
#print axioms RandomTree.Switch.chain
#print axioms RandomTree.dist_symm
#print axioms RandomTree.parent_switch
#print axioms RandomTree.middle_switch
#print axioms RandomTree.difference_switch
#print axioms RandomTree.flexible_of_switches
#print axioms RandomTree.Reserve.row
#print axioms RandomTree.Reserve.activate
#print axioms RandomTree.Reserve.flexible_reserve

-- TableCounts.lean
#print axioms RandomTree.Prune.Periodic.offset_bounds
#print axioms RandomTree.Prune.Periodic.offset_inj
#print axioms RandomTree.Prune.Periodic.end_inj
#print axioms RandomTree.Prune.Periodic.capacity
#print axioms RandomTree.Prune.Periodic.exception

-- TableLabels.lean
#print axioms RandomTree.Prune.Periodic.as_int
#print axioms RandomTree.Prune.Periodic.value_inj
#print axioms RandomTree.Prune.Periodic.central_exclusion
#print axioms RandomTree.Prune.Periodic.earlier
#print axioms RandomTree.Prune.Periodic.inside
#print axioms RandomTree.Prune.Periodic.exact_gap
#print axioms RandomTree.Prune.Periodic.make

-- Taken.lean
#print axioms RandomTree.Supply.Box.window_size
#print axioms RandomTree.Supply.Box.range_size
#print axioms RandomTree.Supply.Box.draw_cost
#print axioms RandomTree.Supply.Box.Pieces.mix_loads
#print axioms RandomTree.Supply.Box.Pieces.mix_counts
#print axioms RandomTree.Supply.Box.Pieces.taken

-- Tests.lean
#print axioms RandomTree.Restricted.testAt_score
#print axioms RandomTree.Restricted.testGoal_forecast
#print axioms RandomTree.Restricted.testGoal_score
#print axioms RandomTree.Restricted.testAt_exposure
#print axioms RandomTree.Restricted.testGoal_exposure
#print axioms RandomTree.Restricted.failure_tests

-- Thinning.lean
#print axioms RandomTree.Reserve.fill_size
#print axioms RandomTree.Reserve.measured.sizes
#print axioms RandomTree.Reserve.thinning

-- Tiling.lean
#print axioms RandomTree.Tiled.sum
#print axioms RandomTree.Tiled.locate
#print axioms RandomTree.Tiled.covers
#print axioms RandomTree.Tiled.finish

-- TilingLimit.lean
#print axioms RandomTree.Supply.cutoff_small
#print axioms RandomTree.Supply.exact_bound
#print axioms RandomTree.Supply.tiling_limit

-- Traffic.lean
#print axioms RandomTree.Placement.valid_record
#print axioms RandomTree.Placement.record_unique
#print axioms RandomTree.Placement.at_most_three
#print axioms RandomTree.Placement.uses_bound
#print axioms RandomTree.Placement.from_counts

-- Transfer.lean
#print axioms RandomTree.Colour.union_bound
#print axioms RandomTree.Colour.positive_outcome
#print axioms RandomTree.Colour.simultaneous
#print axioms RandomTree.Colour.dot_bound
#print axioms RandomTree.Colour.after_edits
#print axioms RandomTree.Colour.transfer

-- TreeCode.lean
#print axioms RandomTree.Shapes.model

-- TreeCodeBranch.lean
#print axioms RandomTree.Shapes.child_iff
#print axioms RandomTree.Shapes.child_depth
#print axioms RandomTree.Shapes.branch_partition
#print axioms RandomTree.Shapes.children_disjoint
#print axioms RandomTree.Shapes.Species.Coding.branch_size
#print axioms RandomTree.Shapes.Species.Coding.root_size
#print axioms RandomTree.Shapes.Species.coding_exists
#print axioms RandomTree.Shapes.Species.represents_exists

-- TreeCodeGraft.lean
#print axioms RandomTree.Shapes.Species.system_leaf
#print axioms RandomTree.Shapes.Species.left_offspring
#print axioms RandomTree.Shapes.Species.right_offspring
#print axioms RandomTree.Shapes.Species.system_pair
#print axioms RandomTree.Shapes.Species.has_system
#print axioms RandomTree.Shapes.Species.change_ground

-- TreeCodeGraph.lean
#print axioms RandomTree.Shapes.Species.System.rise
#print axioms RandomTree.Shapes.Species.System.adjacent
#print axioms RandomTree.Shapes.Species.System.reaches
#print axioms RandomTree.Shapes.Species.System.edges
#print axioms RandomTree.Shapes.Species.System.tree
#print axioms RandomTree.Shapes.Species.System.same
#print axioms RandomTree.Shapes.Species.System.realizes
#print axioms RandomTree.Shapes.Species.realizes

-- TreeCodeIso.lean
#print axioms RandomTree.Shapes.align
#print axioms RandomTree.Shapes.adj_iff
#print axioms RandomTree.Shapes.Species.Coding.iso_of_eq
#print axioms RandomTree.Shapes.Species.parent_iso
#print axioms RandomTree.Shapes.Species.Coding.eq_of_iso
#print axioms RandomTree.Shapes.Species.represents_iff

-- TreeCodeSpecies.lean
#print axioms RandomTree.Shapes.RawTree.unpack_node
#print axioms RandomTree.Shapes.RawTree.weight_node
#print axioms RandomTree.Shapes.RawTree.join_inj
#print axioms RandomTree.Shapes.RawTree.weight_join
#print axioms RandomTree.Shapes.RawTree.mk_bij
#print axioms RandomTree.Shapes.RawTree.size_eq
#print axioms RandomTree.Shapes.RawTree.pos
#print axioms RandomTree.Shapes.RawTree.card_le
#print axioms RandomTree.Shapes.RawTree.cover

-- TrialData.lean
#print axioms RandomTree.Placement.Pools.contribution
#print axioms RandomTree.Placement.TrialData.repair_data

-- Trials.lean
#print axioms RandomTree.Placement.wanted_at
#print axioms RandomTree.Placement.trial_exposure
#print axioms RandomTree.Placement.regroup
#print axioms RandomTree.Placement.observed_sum
#print axioms RandomTree.Placement.predicted_sum

-- Trimming.lean
#print axioms RandomTree.Fractional.load_eq

-- TripleEncoding.lean
#print axioms RandomTree.Supply.encoded
#print axioms RandomTree.Supply.same_outside
#print axioms RandomTree.Supply.encode_agrees
#print axioms RandomTree.Supply.Error.close

-- Uniform.lean

-- UniformCompletion.lean
#print axioms RandomTree.Supply.rounding
#print axioms RandomTree.Supply.uniform_bound
#print axioms RandomTree.Supply.uniform_limit

-- VertexEnergy.lean
#print axioms RandomTree.Rounding.collect
#print axioms RandomTree.Rounding.Bounds.negative_square
#print axioms RandomTree.Rounding.Bounds.v_variance
#print axioms RandomTree.Rounding.vertex_drift

-- WeightedObjectives.lean
#print axioms RandomTree.Supply.Lower.bound
#print axioms RandomTree.Supply.Weighted.choose

-- Window.lean
#print axioms RandomTree.Shear.window_arithmetic
#print axioms RandomTree.Shear.integer_window

-- WindowCounts.lean
#print axioms RandomTree.Supply.Chosen.end_count
#print axioms RandomTree.Supply.Chosen.first_bounds

-- Zones.lean
#print axioms RandomTree.Prune.Near.incr
#print axioms RandomTree.Prune.Near.mono
#print axioms RandomTree.Prune.Near.refl
#print axioms RandomTree.Prune.Near.append
#print axioms RandomTree.Prune.Near.prepend
#print axioms RandomTree.Prune.Near.symm
#print axioms RandomTree.Prune.Near.trans
#print axioms RandomTree.Prune.in_zone
#print axioms RandomTree.Prune.cost_le

-- TreeClasses.lean
#print axioms Unrooted.Matching.path_partition
#print axioms Unrooted.Matching.prepare_first
#print axioms Unrooted.Matching.prepare_family
#print axioms Unrooted.Matching.prepare_numbers
#print axioms Unrooted.Matching.complete
#print axioms Unrooted.Matching.placement
#print axioms Unrooted.two_tests
#print axioms Unrooted.few_copies
#print axioms Unrooted.many_visits
#print axioms Unrooted.bad_roots
#print axioms Unrooted.unrooted_count
#print axioms Unrooted.bounds
#print axioms Unrooted.limits
#print axioms almost_all_trees_up_to_isomorphism

-- SeparatorBound.lean
#print axioms RandomTree.Prune.Rooted.separator

-- Pools.lean
#print axioms RandomTree.Prune.Clean.near_root
#print axioms RandomTree.Prune.Clean.region
#print axioms RandomTree.Prune.add_sites

-- Peeling.lean
#print axioms RandomTree.Prune.mem_selected
#print axioms RandomTree.Prune.clear_set
#print axioms RandomTree.Prune.leaf_at_root
#print axioms RandomTree.Prune.affected_remove
#print axioms RandomTree.Prune.tall_remove
#print axioms RandomTree.Prune.support_remove

-- TwoDensities.lean
#print axioms RandomTree.Prune.selected_count
#print axioms RandomTree.Prune.population

-- EveryRoot.lean
#print axioms RandomTree.Prune.two_densities

-- DegreeTail.lean
#print axioms RandomTree.Prune.affected_mass
#print axioms graceful_with_two_densities

-- Obstruction.lean
#print axioms RandomTree.Prune.middle_count
#print axioms RandomTree.Prune.obstruction

-- AverageRounding.lean
#print axioms RandomTree.Rounding.threshold_linear
#print axioms RandomTree.Rounding.sum_cost
#print axioms RandomTree.Rounding.round_average

-- Move.lean
#print axioms RandomTree.Prune.reattach
#print axioms RandomTree.Prune.Move.cost

-- Repairs.lean
#print axioms RandomTree.Prune.excess_le
#print axioms RandomTree.Prune.trim_high
#print axioms RandomTree.Prune.middle_iff
#print axioms RandomTree.Prune.base_degree
#print axioms RandomTree.Prune.trim_middle
#print axioms RandomTree.Prune.nearby

-- Distance.lean
#print axioms RandomTree.Prune.ends_le
#print axioms RandomTree.Prune.excess_bound
#print axioms RandomTree.Prune.touches
#print axioms RandomTree.Prune.middle_bound
#print axioms RandomTree.Prune.distance_bounds
#print axioms RandomTree.Prune.stability
#print axioms RandomTree.Prune.stability_by_edits
