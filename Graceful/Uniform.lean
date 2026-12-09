import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Count
import Mathlib.Tactic.Push
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Perm
import Mathlib.Combinatorics.SimpleGraph.Acyclic

noncomputable section
namespace RandomTree
open Finset SimpleGraph Filter
open scoped Classical Topology

variable {N : ℕ}

def allTrees (N : ℕ) : Finset (SimpleGraph (Fin N)) := univ.filter SimpleGraph.IsTree
def lengthOf (f : Equiv.Perm (Fin N)) : Sym2 (Fin N) → ℕ :=
  Sym2.lift ⟨fun i j => ((f i).val - ((f j).val : ℤ)).natAbs, fun i j => by
    dsimp
    omega⟩

def AllZeros (G : SimpleGraph (Fin N)) : Prop :=
  ∀ z, ∃ f : Equiv.Perm (Fin N), (f z).val = 0 ∧
    G.edgeFinset.image (lengthOf f) = Icc 1 (N-1)

end RandomTree
