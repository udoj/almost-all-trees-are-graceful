import Graceful.ShapeFinish

noncomputable section
namespace RandomTree.Shapes
open Finset Function SimpleGraph Prune Supply Supply.Box Screen Placement Colour Filter
open scoped Classical Topology
variable {m k t r b d n c : ℕ} {G : SimpleGraph (V m)} {z : V m}
    {Λ : Layout G z k r b b (m+1) t} {W : FixedPart Λ n}
    {q δ ξ u a A ε : ℝ} {p : Law Hue}
    {E J : Type} [Fintype E] [Fintype J] {C : Catalogue Λ E} {F : First C p d J}

def Usual (m k : ℕ) (p : Law Hue) (q ξ δ : ℝ) :=
  prob (product fun _ : Index m => p)
    (fun x => ¬Supply.Typical p q (cutoff (m+1) ξ) x) ≤ 1/4 ∧
  prob (product fun _ : Index m => p)
    (fun x => ¬Ready k p q ξ δ x) < 1/2

end RandomTree.Shapes
