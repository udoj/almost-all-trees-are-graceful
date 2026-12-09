import Graceful.Marked
import Mathlib.Logic.Equiv.Fintype
import Graceful.TrialData

noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function Filter
open scoped Classical

variable {N : ℕ} {G : SimpleGraph (Fin N)} {a b c : Fin N} {i j r : ℕ}

def Near (G : SimpleGraph (Fin N)) : ℕ → Fin N → Fin N → Prop
  | 0, a, b => a = b
  | i+1, a, b => Near G i a b ∨ ∃ c, Near G i a c ∧ G.Adj c b

theorem Near.incr (h : Near G i a b) : Near G (i+1) a b := by
  rw [Near];exact Or.inl h

theorem Near.mono (h : Near G i a b) (hij : i ≤ j) : Near G j a b := by
  induction hij with
  | refl => exact h
  | step _ ih => exact ih.incr

theorem Near.refl (a : Fin N) : Near G i a a := by
  apply Near.mono (i:=0) _ (Nat.zero_le _)
  rfl

theorem Near.append (h : Near G i a b) (he : G.Adj b c) : Near G (i+1) a c := by
  rw [Near];exact Or.inr ⟨b,h,he⟩

theorem Near.prepend (h : Near G i b c) (he : G.Adj a b) : Near G (i+1) a c := by
  induction i generalizing c with
  | zero =>
    change b = c at h
    subst c
    exact (Near.refl a).append he
  | succ i ih =>
    rw [Near] at h
    rcases h with h|⟨v,hv,ha⟩
    · exact (ih h).incr
    exact (ih hv).append ha

theorem Near.symm (h : Near G i a b) : Near G i b a := by
  induction i generalizing b with
  | zero => exact Eq.symm (show a = b from h)
  | succ i ih =>
    rw [Near] at h
    rcases h with h|⟨v,hv,ha⟩
    · exact (ih h).incr
    exact (ih hv).prepend ha.symm

theorem Near.trans (h : Near G i a b) (he : Near G j b c) : Near G (i+j) a c := by
  induction j generalizing c with
  | zero => change b = c at he;subst c;exact h
  | succ j ih =>
    rw [Near] at he
    rcases he with he|⟨v,hv,ha⟩
    · exact (ih he).incr
    exact (ih hv).append ha

def zone (G : SimpleGraph (Fin N)) (r : ℕ) (S : Finset (Fin N)) :=
  univ.filter fun y => ∃ x ∈ S, Near G r x y

theorem in_zone {S : Finset (Fin N)} :
    a ∈ zone G r S ↔ ∃ x ∈ S, Near G r x a := by simp [zone]

def heavy (G : SimpleGraph (Fin N)) (K : ℕ) := univ.filter fun v => K < G.degree v
def mass (G : SimpleGraph (Fin N)) (K : ℕ) := ∑ v ∈ heavy G K, G.degree v

theorem cost_le (G : SimpleGraph (Fin N)) (K : ℕ) (S : Finset (Fin N)) :
    (∑ i ∈ S, G.degree i) ≤ S.card*K + mass G K := by
  have hu : S ⊆ (S \ heavy G K) ∪ heavy G K := by
    intro i hi
    by_cases he : i ∈ heavy G K
    · exact mem_union_right _ he
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,he⟩)
  apply le_trans (sum_le_sum_of_subset hu)
  rw [sum_union sdiff_disjoint]
  apply Nat.add_le_add_right
  have h₁ : ∑ i ∈ S \ heavy G K, G.degree i ≤ ∑ _i ∈ S \ heavy G K, K := by
    apply sum_le_sum
    intro i hi
    exact le_of_not_gt fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  simpa using h₁.trans (sum_le_sum_of_subset (sdiff_subset : S \ heavy G K ⊆ S))

end RandomTree.Prune
