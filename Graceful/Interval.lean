import Graceful.FractionalCompletion
import Graceful.Independent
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
import Graceful.Uniform
import Graceful.Room
import Graceful.Prefix
import Graceful.Marked
import Mathlib.Logic.Equiv.Fintype
import Graceful.Corrected
import Graceful.Pipeline

/-! Separate the uncoloured interval problem, the counts after the
random restriction, and the construction on the forest. -/
noncomputable section
namespace RandomTree.Screen
open Finset Function Slot Fractional Colour Placement Filter SimpleGraph Prune
open scoped Classical Topology
variable {N K : ℕ} {q ε ξ σ : ℝ} {U V : Finset (Slot N)} {x : Draw N → Hue}

def cutoff (N : ℕ) (ξ : ℝ) : ℕ := ⌈ξ*((N:ℝ)-1)⌉₊
def domain (N K : ℕ) : Finset (Slot N) :=
  (univ.image parent ∪ univ.image pos) ∪ (Icc 1 (N-1-K)).image diff

def Allowed (K : ℕ) (q ε : ℝ) (V U : Finset (Slot N)) (x : Draw N → Hue) :=
  U ⊆ V ∧ ∃ (hn : 0 < N) (y : Draw N → Hue) (D : Finset (Draw N)),
    encodes hn U y ∧ (∀ j ∉ D, x j = y j) ∧ SparseEdits K (tolerance q ε) D

def ListsAt (N : ℕ) (q ξ : ℝ) (x : Draw N → Hue) :=
  let K := cutoff N ξ
  let V := domain N K
  ∀ U, Allowed K q (accuracy q) V U x →
    Nonempty (Edited x K q (density5 q) (accuracy q) ξ V U)

def RangeOK (q ξ : ℝ) :=
  0 < ξ ∧ ξ ≤ (accuracy q)^2/4 ∧ ξ < tolerance q (accuracy q)

def IntervalWeights : Prop :=
  ∀ q : ℝ, 0 < q → q < 1/100 → ∀ ξ, RangeOK q ξ →
    ∀ᶠ N : ℕ in atTop, ∃ u v, IntegerPlan N (cutoff N ξ) (accuracy q) ξ
      (domain N (cutoff N ξ)) u v

theorem prob_le {A : Type} [Fintype A] (p : Law A) {P Q : A → Prop}
    (h : ∀ a, P a → Q a) : prob p P ≤ prob p Q := by
  unfold prob
  apply mono
  intro x
  by_cases hx : P x
  · rw [if_pos hx,if_pos (h x hx)]
  rw [if_neg hx]
  split <;> norm_num

theorem law_lower (hq : 0 < q) (hp : 3*q < 1) (ht : q < 1/100) (c : Hue) :
    q ≤ (law q hq hp.le).mass c := by
  simp only [law]
  split
  · exact le_rfl
  split <;> linarith

theorem accuracy_pos (hq : 0 < q) : 0 < accuracy q := by
  have := Placement.density_pos hq
  unfold accuracy
  positivity

end RandomTree.Screen
