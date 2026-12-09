import Graceful.Room

noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function Filter
open scoped Classical
variable {N k t : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N} {A B : Finset (Fin N)}

def ParentSite (G : SimpleGraph (Fin N)) (a : Fin N) : Prop :=
  ∃ x y, G.Adj a x ∧ G.Adj x y ∧ a ≠ y ∧ G.degree x = 2 ∧ G.degree y = 1

structure Separated (G : SimpleGraph (Fin N)) (z : Fin N) (K : ℕ)
    (S : Finset (Fin N)) : Prop where
  away : ∀ i ∈ S, ¬ Near G 12 z i
  apart : ∀ i ∈ S, ∀ j ∈ S, Near G 12 i j → i = j
  bounded : ∀ i ∈ S, ∀ v, Near G 12 i v → G.degree v ≤ K

theorem Separated.mono (h : Separated G z k B) (hs : A ⊆ B) : Separated G z k A :=
  ⟨fun i hi => h.away i (hs hi),fun i hi j hj => h.apart i (hs hi) j (hs hj),
    fun i hi => h.bounded i (hs hi)⟩

structure Sites (G : SimpleGraph (Fin N)) (z : Fin N) (K r s : ℕ) where
  parents : Finset (Fin N)
  stars : Finset (Fin N)
  pcount : parents.card = r
  scount : stars.card = s
  apart : Disjoint parents stars
  paths : ∀ a ∈ parents, ParentSite G a
  high : ∀ b ∈ stars, 8 ≤ G.degree b
  separated : Separated G z K (parents ∪ stars)

end RandomTree.Prune
