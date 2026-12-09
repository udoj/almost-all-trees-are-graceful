# Individual trees and the rounding estimate

## The two families

[Theorem 8.2](TreeClasses.pdf#page=26) applies to every sufficiently large tree which fails to be 0-rotatable. It therefore applies to every sufficiently large nongraceful tree.

For fixed integers a ≥ 1 and k ≥ 10, there are integers L and n₀ such that if n ≥ n₀ and at most n/L edge deletions suffice to bring the maximum degree down to k, fewer than n/a edge replacements suffice to reach the union of the following families.

* Trees of maximum degree at most seven.
* Trees without a leaf adjacent to a vertex of degree two.

The dependence of L on both a and k matters. The nearer family can change with the tree. The theorem gives neither a fixed bound on the number of replacements nor a way to extend a graceful labelling across them.

## From the paper to the formal statements

| Paper | Lean | Content |
| --- | --- | --- |
| [Theorem 8.1](TreeClasses.pdf#page=24) | [graceful_with_two_densities](DegreeTail.lean#L47) | Distinct attachment vertices, degree at least eight, and a bound on the sum of degrees above k. The concluding labelling is a permutation and the lengths give a bijection. |
| [Equation (8.2)](TreeClasses.pdf#page=26) | [obstruction](Obstruction.lean#L22) | Either the number of middle vertices or the degree sum above seven is small, unless the degree sum above k is large. |
| [Lemma 8.3](TreeClasses.pdf#page=26) | [distance_bounds](Distance.lean#L125) | An upper bound witnessed by a tree on exactly the same vertices and a lower bound for every candidate tree. |
| [Theorem 8.2](TreeClasses.pdf#page=26) | [stability_by_edits](Distance.lean#L156) | The comparison graph of maximum degree k may be arbitrary. Taking it to be the forest obtained by deleting edges gives the printed result. |
| [Lemma 7.1](TreeClasses.pdf#page=13) | [round](Graceful/Rounding.lean) and [threshold_linear](AverageRounding.lean#L8) | A sufficient size bound linear in the parameter bounding the pair weights. |
| [Appendix A](TreeClasses.pdf#page=29) | [round_average](AverageRounding.lean#L74) | An estimate depending on the sum of squared pair weights, indexed by ordered pairs of distinct vertices. |

The main statement in [TreeClasses.lean](TreeClasses.lean#L388) is unchanged. [Lemma 3.1](TreeClasses.pdf#page=4) now excludes a star rooted at its centre directly. Each remaining reduction removes one or two vertices, giving the geometric factor 1/(1 − z − z²). The revised proof of the main theorem uses 4,671 project declarations.

## The deterministic argument

The boundary condition in [Proposition 6.2](TreeClasses.pdf#page=11) is needed only for outside vertices of degree greater than k. This is the field Region.boundary in [ShapeOrder.lean](Graceful/ShapeOrder.lean). The weaker condition allows the following construction.

1. [SeparatorBound.lean](SeparatorBound.lean) cuts the induced forest into small components. [Pools.lean](Pools.lean) bounds the cost of avoiding the root and vertices of high degree.
2. [Peeling.lean](Peeling.lean) proves that two vertex counts survive the deletion of a leaf at the root. Counting a root of degree seven in the second count compensates for the loss of one neighbour. [TwoDensities.lean](TwoDensities.lean) selects the two separated sets.
3. [EveryRoot.lean](EveryRoot.lean#L64) proves a sufficient condition using the size of the set within distance 24 of a vertex of degree greater than k. [DegreeTail.lean](DegreeTail.lean) bounds that size by a multiple of the degree sum.
4. [Move.lean](Move.lean#L19) verifies that reattaching a child subtree to the root preserves the tree. [Repairs.lean](Repairs.lean) applies this operation to reduce either the sum of degrees in excess of seven or the number of degree-two neighbours of leaves. [Distance.lean](Distance.lean) proves both bounds and the final implication.

[Uniform.lean](Graceful/Uniform.lean#L33) defines AllZeros by equality of the set of lengths with the interval from 1 to n−1. For a tree this is equivalent to the edge bijection in Theorem 8.1, as shown in [EdgeBijection.lean](Graceful/EdgeBijection.lean). The condition on the second family uses [middle_iff](Repairs.lean#L74). Natural number subtraction in [excess](Repairs.lean#L9) takes the positive part. The two inequalities in [distance_bounds](Distance.lean#L125) avoid a convention for the minimum of an empty set.

## The change in the matching proof

In [VertexEnergy.lean](Graceful/VertexEnergy.lean#L38) the correction to the residual is nonnegative and the residual is bounded below by minus the edge size. The new estimate uses these two facts directly. It removes the squared pair parameter from the error term. [AverageRounding.lean](AverageRounding.lean) then discards the edges whose sum of pair weights exceeds a fixed bound. The sum of the weights of these edges is controlled by interchanging the order of summation.

The argument with prescribed colours in Section 7.1 is [restrict_and_round](Graceful/Reweight.lean). It still uses a uniform pair bound for concentration. The average estimate alone does not justify that step.
