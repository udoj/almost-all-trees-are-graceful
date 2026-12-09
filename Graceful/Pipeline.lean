import Graceful.Realization

/-! A finite criterion. The three probability estimates concern the same
draw. No independence between the three good events is required. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function Placement Colour Rounding Restricted Real Filter
open scoped Classical Topology

theorem prob_split {A : Type} [Fintype A] (p : Law A) (U V W : A → Prop)
    (h : ∀ x, U x → V x ∨ W x) : prob p U ≤ prob p V + prob p W := by
  unfold prob
  rw [← Colour.add]
  apply mono
  intro x
  by_cases hu : U x
  · rw [if_pos hu]
    rcases h x hu with hv|hw
    · rw [if_pos hv];split <;> norm_num
    rw [if_pos hw];split <;> norm_num
  rw [if_neg hu];split <;> split <;> norm_num

variable {N K k r s b t d : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N}
    {y : Draw N → Hue} {L : Layout G z k r s b K t} {E J : Type} {p : Law Hue}
    {C : Catalogue L E} [Fintype E] [Fintype J] {I : Initial C} {F : First C p d J}
    {w : Triple N → ℝ} {ε B : ℝ}

variable [DecidableEq E]
end RandomTree.Prune
