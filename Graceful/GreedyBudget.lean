import Graceful.Lists

/-! Upper bound per omitted vertex in the greedy extension. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function Placement Colour Filter
open scoped Classical Topology
variable {N K k d : ℕ} {G : SimpleGraph (Fin N)} {p : Law Hue}

def factor (K : ℕ) := 32*(K+2)^5

end RandomTree.Prune
