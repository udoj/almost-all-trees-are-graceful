import Graceful.TreeCodeIso
import Graceful.TreeCodeGraph
import Graceful.TreeCodeSpecies

/-! Finite rooted graphs up to root-preserving isomorphism correspond
exactly to the levels of this species. -/
noncomputable section
namespace RandomTree.Shapes
open SimpleGraph

theorem model : ∃ (T : Type) (S : Species T),
    (∀ {n : ℕ} (G : SimpleGraph (Fin n)), G.IsTree →
      ∀ z, ∃ x ∈ S.level n, S.Represents G z x) ∧
    (∀ {n : ℕ} (x : T), x ∈ S.level n →
      ∃ (G : SimpleGraph (Fin n)) (z : Fin n), G.IsTree ∧ S.Represents G z x) ∧
    (∀ {n : ℕ} {G H : SimpleGraph (Fin n)} {z u : Fin n} {x y : T},
      G.IsTree → H.IsTree → S.Represents G z x → S.Represents H u y →
      (x = y ↔ ∃ e : G ≃g H, e z = u)) := by
  refine ⟨TreeCode,treeSpecies,?_,?_,?_⟩
  · intro n G ht z
    exact treeSpecies.represents_exists G ht z
  · intro n x hx
    exact treeSpecies.realizes x hx
  intro n G H z u x y _ _ hx hy
  exact Species.represents_iff hx hy

end RandomTree.Shapes
