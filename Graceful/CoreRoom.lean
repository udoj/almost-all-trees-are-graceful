import Graceful.DensityRoom

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
variable {G : SimpleGraph (V m)} {z : V m} {Λ : Layout G z k r s b K t}
    {W : FixedPart Λ n}

structure CutBound (q : ℝ) (p : Law Hue) (k K d : ℕ) : Prop where
  pos : 0 < d
  order : k ≤ K
  share : 1 ≤ q*d
  greedy : (Prune.factor K:ℝ) ≤ Prune.rate p K * d
  loss : (Prune.factor K:ℝ) ≤ tol q/10000 * d

end RandomTree.Supply.Box
