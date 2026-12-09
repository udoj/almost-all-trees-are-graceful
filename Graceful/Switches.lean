import Graceful.Tiling
import Graceful.Robust

/-! Each incidence in the auxiliary graph has a private path.
Its five switches point either to that path or to the five external slots.
Four of the latter are shared within a row. A matching chooses which incidence
uses them. This avoids chains between consecutive paths. -/
noncomputable section
namespace RandomTree
open Finset Slot
open scoped Classical
variable {N : ℕ}

def Switch (H : Bag N) (a b : Slot N) : Prop :=
  Tiled (H + unitSlot a) ∧ Tiled (H + unitSlot b)

theorem Switch.chain {H K : Bag N} {a b c : Slot N} (h : Switch H a b) (k : Switch K b c) :
    Switch (H + K + unitSlot b) a c := by
  constructor
  · convert h.1.add k.1 using 1
    ac_rfl
  · convert h.2.add k.2 using 1
    ac_rfl

theorem dist_symm (a b : Fin N) : distLabel a b = distLabel b a := by
  unfold distLabel;omega

theorem parent_switch (a c x y : Fin N) (h : a.val+c.val = x.val+y.val) :
    Switch (unitSlot (pos x) + unitSlot (pos y) + unitSlot (diff (distLabel a x)) +
      unitSlot (diff (distLabel x y))) (parent a) (parent c) := by
  have he : distLabel c y = distLabel a x := by unfold distLabel;omega
  constructor
  · convert Tiled.path a x y using 1
    unfold pathBag;ac_rfl
  · convert Tiled.path c y x using 1
    unfold pathBag;rw [he,dist_symm y x];ac_rfl

theorem middle_switch (a x u y : Fin N) (h : a.val+y.val = x.val+u.val) :
    Switch (unitSlot (parent a) + unitSlot (pos y) + unitSlot (diff (distLabel a x)) +
      unitSlot (diff (distLabel x y))) (pos x) (pos u) := by
  have he : distLabel a u = distLabel x y := by unfold distLabel;omega
  have he' : distLabel u y = distLabel a x := by unfold distLabel;omega
  constructor
  · convert Tiled.path a x y using 1
    unfold pathBag;ac_rfl
  · convert Tiled.path a u y using 1
    unfold pathBag;rw [he,he'];ac_rfl

theorem difference_switch (a x y : Fin N) :
    Switch (unitSlot (parent a) + unitSlot (pos x) + unitSlot (pos y) +
      unitSlot (diff (distLabel x y))) (diff (distLabel a x)) (diff (distLabel a y)) := by
  constructor
  · convert Tiled.path a x y using 1
    unfold pathBag;ac_rfl
  · convert Tiled.path a y x using 1
    unfold pathBag;rw [dist_symm y x];ac_rfl

def Flexible (H U : Bag N) := Tiled H ∧ Tiled (H + U)

/-- A private path and five switches suffice to absorb a prescribed vector of
five external slots. The vector need not itself be a path. -/
theorem flexible_of_switches (s t : Fin 5 → Slot N) (J : Fin 5 → Bag N)
    (hs : Tiled (∑ i, unitSlot (s i))) (h : ∀ i, Switch (J i) (s i) (t i)) :
    Flexible ((∑ i, J i) + ∑ i, unitSlot (s i)) (∑ i, unitSlot (t i)) := by
  constructor
  · rw [← sum_add_distrib]
    exact Tiled.sum (fun i _ => (h i).1)
  · rw [add_right_comm,← sum_add_distrib]
    exact (Tiled.sum (fun i _ => (h i).2)).add hs

namespace Reserve
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]

def privateSlots (t : V → Finset W) (H : V → W → Bag N) (U : V → Bag N) : Bag N :=
  ∑ i, ((∑ w ∈ t i, H i w) + U i)

omit [Fintype V] [Fintype W] in
theorem row {s : Finset W} {H : W → Bag N} {U : Bag N} {B : W → Bag N}
    (h : ∀ w ∈ s, Flexible (H w) (U + B w)) {w : W} (hw : w ∈ s) :
    Tiled ((∑ j ∈ s, H j) + U + B w) := by
  rw [← sum_erase_add s H hw,add_assoc,add_assoc]
  apply Tiled.add
  · exact Tiled.sum (fun i hi => (h i (mem_of_mem_erase hi)).1)
  simpa only [add_assoc] using (h w hw).2

omit [Fintype W] in
theorem activate {t : V → Finset W} {H : V → W → Bag N} {U : V → Bag N} {B : W → Bag N}
    (h : ∀ i, ∀ w ∈ t i, Flexible (H i w) (U i + B w))
    {S : Finset W} {f : V → W} (hin : Function.Injective f)
    (hf : ∀ i, f i ∈ t i) (hs : univ.image f = S) :
    Tiled (privateSlots t H U + ∑ w ∈ S, B w) := by
  rw [privateSlots,← hs,sum_image (fun _ _ _ _ he => hin he),← sum_add_distrib]
  exact Tiled.sum (fun i _ => row (h i) (hf i))

theorem flexible_reserve (R Q : Finset W) (l : ℕ) (hp : R ∪ Q = univ)
    (hd : Disjoint R Q) (hr : 2*Q.card ≤ R.card) (hq : 1 ≤ Q.card) (hl : 2*l ≤ Q.card) :
    let n := R.card + Q.card - l
    ∃ t : Fin n → Finset W, (∑ i, (t i).card) ≤ 96*n ∧
    ∀ (H : Fin n → W → Bag N) (U : Fin n → Bag N) (B : W → Bag N),
    (∀ i, ∀ w ∈ t i, Flexible (H i w) (U i + B w)) →
    ∀ Z ⊆ Q, Z.card = l → Tiled (privateSlots t H U + ∑ w ∈ univ \ Z, B w) := by
  obtain ⟨t,ht,he⟩ := reserve_graph R Q l hp hd hr hq hl
  refine ⟨t,ht,?_⟩
  intro H U B h Z hz hc
  obtain ⟨f,hin,hf,hs⟩ := he Z hz hc
  exact activate h hin hf hs

end Reserve
end RandomTree
