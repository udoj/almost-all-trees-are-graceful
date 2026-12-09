import Graceful.Completion

/-! Resource counts. A sum of path vectors is an exact packing when its
target has only zero and one as entries. -/
noncomputable section
namespace RandomTree
open Finset
open scoped Classical
inductive Slot (N : ℕ)
  | parent : Fin N → Slot N
  | pos : Fin N → Slot N
  | diff : ℕ → Slot N
  deriving DecidableEq

abbrev Bag (N : ℕ) := Slot N → ℕ
variable {N : ℕ}
open Slot

def unitSlot (s : Slot N) : Bag N := fun t => if s = t then 1 else 0
def pathBag (a x y : Fin N) : Bag N :=
  unitSlot (parent a) + unitSlot (pos x) + unitSlot (pos y) +
  unitSlot (diff (distLabel a x)) + unitSlot (diff (distLabel x y))

def demand (A P : Finset (Fin N)) (D : Finset ℕ) : Bag N
  | parent a => if a ∈ A then 1 else 0
  | pos x => if x ∈ P then 1 else 0
  | diff d => if d ∈ D then 1 else 0

inductive Tiled : Bag N → Prop
  | empty : Tiled 0
  | path (a x y : Fin N) : Tiled (pathBag a x y)
  | add {H K : Bag N} : Tiled H → Tiled K → Tiled (H+K)

namespace Tiled
theorem sum {I : Type} {s : Finset I} {t : I → Bag N}
    (h : ∀ i ∈ s, Tiled (t i)) : Tiled (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact empty
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact add (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem locate {B : Bag N} (ht : Tiled B) (hc : ∀ a, B (parent a) ≤ 1) :
    ∃ X Y : Fin N → Fin N, ∀ s, 0 < B s →
      ∃ a, 0 < B (parent a) ∧ 0 < pathBag a (X a) (Y a) s := by
  induction ht with
  | empty => exact ⟨id,id,fun _ h => False.elim (lt_irrefl _ h)⟩
  | path a x y =>
    refine ⟨fun _ => x, fun _ => y, fun s h => ⟨a,?_,h⟩⟩
    simp [pathBag,unitSlot]
  | @add H K _ _ ih ik =>
    simp only [Pi.add_apply] at hc
    obtain ⟨X,Y,h⟩ := ih (fun i => by have := hc i;omega)
    obtain ⟨X',Y',h'⟩ := ik (fun i => by have := hc i;omega)
    refine ⟨fun a => if 0 < H (parent a) then X a else X' a,
      fun a => if 0 < H (parent a) then Y a else Y' a,?_⟩
    intro s hs
    rw [Pi.add_apply] at hs
    by_cases hh : 0 < H s
    · obtain ⟨a,ha,he⟩ := h s hh
      refine ⟨a,by rw [Pi.add_apply];omega,?_⟩
      simpa only [if_pos ha] using he
    obtain ⟨a,ha,he⟩ := h' s (by omega)
    have hn : ¬0 < H (parent a) := by have := hc a;omega
    refine ⟨a,by rw [Pi.add_apply];omega,?_⟩
    simpa only [if_neg hn] using he

theorem covers {A P : Finset (Fin N)} {D : Finset ℕ} (ht : Tiled (demand A P D)) :
    Covers A P D := by
  obtain ⟨X,Y,h⟩ := ht.locate (by intro a; simp [demand]; split <;> omega)
  refine ⟨X,Y,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,he⟩ := h (pos x) (by simp [demand,hx])
    have hm : a ∈ A := by
      by_cases hh : a ∈ A
      · exact hh
      · simp [demand,hh] at ha
    simp [pathBag,unitSlot] at he
    by_cases he' : X a = x
    · exact mem_union_left _ (mem_image.mpr ⟨a,hm,he'⟩)
    have hy : Y a = x := by
      apply Classical.byContradiction
      intro hn
      simp [he',hn] at he
    exact mem_union_right _ (mem_image.mpr ⟨a,hm,hy⟩)
  · intro d hd
    obtain ⟨a,ha,he⟩ := h (diff d) (by simp [demand,hd])
    have hm : a ∈ A := by
      by_cases hh : a ∈ A
      · exact hh
      · simp [demand,hh] at ha
    simp [pathBag,unitSlot] at he
    by_cases he' : distLabel a (X a) = d
    · exact mem_union_left _ (mem_image.mpr ⟨a,hm,he'⟩)
    have hy : distLabel (X a) (Y a) = d := by
      apply Classical.byContradiction
      intro hn
      simp [he',hn] at he
    exact mem_union_right _ (mem_image.mpr ⟨a,hm,hy⟩)

theorem finish {G : SimpleGraph (Fin N)} {z : Fin N} (L : Core G z) (ht : G.IsTree)
    (h : Tiled (demand L.A L.P L.D)) :
    ∃ f : Equiv.Perm (Fin N), (∀ i ∈ L.C, f i = L.f i) ∧ (f z).val = 0 ∧
      G.edgeFinset.image (lengthOf f) = Icc 1 (N-1) :=
  L.finish ht h.covers

end Tiled
end RandomTree
