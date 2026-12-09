import Graceful.Stock

/-! Independent choices of disjoint resources. The same forbidden set
is passed to every step, enlarged by all preceding choices. -/
noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Slot
open scoped Classical
variable {N k l m : ℕ} {U : Slot N → Prop} {P Q : Bag N → Prop}

def Fresh (U : Slot N → Prop) (B Z : Finset (Slot N)) :=
  ∀ i ∈ Z, U i ∧ i ∉ B

def Make (U : Slot N → Prop) (m k : ℕ) (P : Bag N → Prop) :=
  ∀ B : Finset (Slot N), B.card+k ≤ m → ∃ Z, Z.card = k ∧ Fresh U B Z ∧ P (bag Z)

theorem Fresh.join {B X Y : Finset (Slot N)} (h : Fresh U B X) (g : Fresh U (B ∪ X) Y) :
    Fresh U B (X ∪ Y) ∧ Disjoint X Y := by
  refine ⟨?_,disjoint_left.mpr fun i hi hj => (g i hj).2 (mem_union_right _ hi)⟩
  intro i hi
  rcases mem_union.mp hi with ht|ht
  · exact h i ht
  exact ⟨(g i ht).1,fun he => (g i ht).2 (mem_union_left _ he)⟩

theorem Make.map (h : Make U m k P) (f : ∀ A, P A → Q A) : Make U m k Q := by
  intro B hB
  obtain ⟨Z,hs,hf,hp⟩ := h B hB
  exact ⟨Z,hs,hf,f _ hp⟩

theorem Make.seq (h : Make U m k P)
    (f : ∀ A, P A → Make U m l (fun D => Q (A+D))) : Make U m (k+l) Q := by
  intro B hB
  obtain ⟨X,hx,hu,hp⟩ := h B (by omega)
  have hb := card_union_le B X
  obtain ⟨Y,hy,hv,hq⟩ := f _ hp (B ∪ X) (by omega)
  obtain ⟨hf,hd⟩ := hu.join hv
  exact ⟨X ∪ Y,by rw [card_union_of_disjoint hd,hx,hy],hf,by rwa [bag_of_disjoint hd]⟩

theorem Supply.start {T : Task N} (hs : Supply U m T) (F : Finset (Slot N))
    (hf : F.card ≤ k+l)
    (f : ∀ X, T X → Disjoint X F → X.card = k ∧ Make U m l (fun D => Q (bag X+D))) :
    Make U m (k+l) Q := by
  intro B hB
  have hh := card_union_le B F
  obtain ⟨X,hx,hu⟩ := hs (B ∪ F) (by omega)
  have hd : Disjoint X F := disjoint_left.mpr fun i hi hi' => (hu i hi).2 (mem_union_right _ hi')
  have hx' : Fresh U B X := fun i hi => ⟨(hu i hi).1,fun e => (hu i hi).2 (mem_union_left _ e)⟩
  obtain ⟨ha,hb⟩ := f X hx hd
  have hg := card_union_le B X
  obtain ⟨Y,hy,hv,hq⟩ := hb (B ∪ X) (by omega)
  obtain ⟨hw,hd'⟩ := hx'.join hv
  exact ⟨X ∪ Y,by rw [card_union_of_disjoint hd',ha,hy],hw,by rwa [bag_of_disjoint hd']⟩

theorem Supply.make {T : Task N} (h : Supply U m T) (f : ∀ X, T X → X.card = k ∧ P (bag X)) :
    Make U m k P := by
  intro B hB
  obtain ⟨Z,hs,hf⟩ := h B (by omega)
  exact ⟨Z,(f Z hs).1,hf,(f Z hs).2⟩

theorem make_zero (h : P 0) : Make U m 0 P :=
  fun _ _ => ⟨∅,rfl,by simp [Fresh],by simpa [bag] using h⟩

theorem make_sum {I : Type} (s : Finset I) (a : I → ℕ) (p : I → Bag N → Prop)
    (h : ∀ i ∈ s, Make U m (a i) (p i)) :
    Make U m (∑ i ∈ s, a i) (fun A => ∃ f : I → Bag N,
      (∀ i ∈ s, p i (f i)) ∧ A = ∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact make_zero ⟨fun _ => 0,by simp,by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    apply (h i (mem_insert_self _ _)).seq
    intro A ha
    apply (ih (fun j hj => h j (mem_insert_of_mem hj))).map
    rintro D ⟨f,hf,rfl⟩
    refine ⟨update f i A,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hm
      · simpa using ha
      rw [update_of_ne (show j ≠ i by rintro rfl;contradiction)]
      exact hf j hm
    rw [sum_insert hi,update_self]
    congr 1
    exact sum_congr rfl fun j hj => (update_of_ne (show j ≠ i by rintro rfl;contradiction) _ _).symm

end RandomTree.Reserve
