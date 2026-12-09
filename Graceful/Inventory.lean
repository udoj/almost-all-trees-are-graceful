import Graceful.ReserveBalance
import Graceful.Pipeline

noncomputable section
namespace RandomTree
open Finset Function Placement Slot SimpleGraph
open scoped Classical
variable {N r : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N}

def Core.resources (L : Core G z) :=
  L.A.image parent ∪ (L.P.image pos ∪ L.D.image diff)

theorem Core.bag_resources (L : Core G z) :
    demand L.A L.P L.D = bag L.resources := by
  ext i
  cases i <;> simp [bag_apply,resources,demand]

theorem Core.profile_resources {L : Core G z} (ha : L.A.card = r)
    (hp : L.P.card = 2*r) (hd : L.D.card = 2*r) :
    ∀ j, profile L.resources j = quota r j := by
  have h₀ : group L.resources 0 = L.A.image parent := by
    ext i;cases i <;> simp [resources,group,part]
  have h₁ : group L.resources 1 = L.P.image pos := by
    ext i;cases i <;> simp [resources,group,part]
  have h₂ : group L.resources 2 = L.D.image diff := by
    ext i;cases i <;> simp [resources,group,part]
  intro j
  fin_cases j
  · change (group L.resources 0).card = r
    rw [h₀,card_image_of_injective _ (fun _ _ e => Slot.parent.inj e),ha]
  · change (group L.resources 1).card = 2*r
    rw [h₁,card_image_of_injective _ (fun _ _ e => Slot.pos.inj e),hp]
  change (group L.resources 2).card = 2*r
  rw [h₂,card_image_of_injective _ (fun _ _ e => Slot.diff.inj e),hd]

namespace Prune
variable {k K s b t d : ℕ} {L : Layout G z k r s b K t} {E J : Type}
    {C : Catalogue L E} [Fintype E] [Fintype J] {p : Colour.Law Hue}
    {I : Initial C} {F : First C p d J} {y : Draw N → Hue}

end Prune
end RandomTree
