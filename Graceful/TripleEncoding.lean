import Graceful.EndIntervals

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

variable {x : Index m → Hue} {A P : Finset (Label m)} {D : Finset ℕ} {ρ : ℝ}

def triple (A P : Finset (Label m)) (D : Finset ℕ) :=
  A.image parent ∪ (P.image pos ∪ D.image diff)

def encode (A P : Finset (Label m)) (D : Finset ℕ) (x : Index m → Hue) : Index m → Hue :=
  fun i => if i.1 then (if i.2.val ∈ D then 1 else if x i = 1 then 2 else x i)
    else if i.2 ∈ A then 0 else if i.2 ∈ P then 1 else 2

theorem encoded (ha : Disjoint A P) (hd : D ⊆ Icc 1 (m-K)) (x : Index m → Hue) :
    encodes (Nat.succ_pos m) (triple A P D) (encode A P D x) := by
  intro i
  cases i with
  | parent t =>
    simp [triple,inRange,encode,draw,tint]
    split_ifs <;> simp_all
  | pos t =>
    have hh : t ∈ A → t ∉ P := fun h => disjoint_left.mp ha h
    simp [triple,inRange,encode,draw,tint]
    split_ifs <;> simp_all
  | diff d =>
    by_cases h : d ≤ m
    · simp [triple,inRange,encode,draw,tint,Nat.lt_succ_of_le h]
      split_ifs <;> simp_all
    have hh : d ∉ D := fun hu => h ((mem_Icc.mp (hd hu)).2.trans (Nat.sub_le _ _))
    simp [triple,hh,inRange,show ¬d < m+1 by omega]

theorem same_outside {α : Type} [DecidableEq α] {S T : Finset α} {u : α}
    (h : u ∉ changes S T) : u ∈ S ↔ u ∈ T := by
  simp only [changes,mem_union,mem_sdiff] at h
  tauto

theorem encode_agrees (A P : Finset (Label m)) (D : Finset ℕ) (K : ℕ) (x : Index m → Hue) :
    ∀ i ∉ changed K (changes A (originalA x)) (changes P (originalP x))
        (changes D (originalD K x)), x i = encode A P D x i := by
  rintro ⟨b,u⟩ hn
  rw [changed,mem_filter,and_iff_right (mem_univ _),not_or,not_not] at hn
  cases b
  · have h : u ∉ changes A (originalA x) ∧ u ∉ changes P (originalP x) :=
      not_or.mp (mt mem_union.mpr hn.2)
    have ha : u ∈ A ↔ x (false,u) = 0 := by simpa [originalA] using same_outside h.1
    have hp : u ∈ P ↔ x (false,u) = 1 := by simpa [originalP] using same_outside h.2
    simp only [encode,Bool.false_eq_true,if_false,ha,hp]
    generalize x (false,u) = j
    fin_cases j <;> rfl
  have hl := hn.1
  simp [live,Placement.depth] at hl
  have hh : u.val ∈ Icc 1 (m-K) := mem_Icc.mpr (by omega)
  have hd : u.val ∉ changes D (originalD K x) := hn.2
  have h : u.val ∈ D ↔ x (true,u) = 1 := by
    simpa [originalD,hh,lab_same] using same_outside hd
  simp only [encode,if_true,h]
  split <;> simp_all

theorem Error.close (h : Error K ρ A P D x) (hr : 0 < ρ) (hk : K ≤ m)
    (ha : Disjoint A P) (hd : D ⊆ Icc 1 (m-K)) : Close K ρ (triple A P D) x := by
  refine ⟨?_,_,_,encoded ha hd x,encode_agrees A P D K x,EndBounds.sparse h hk hr⟩
  intro i hi
  cases i <;> simp [triple,Screen.domain] at hi ⊢
  exact mem_Icc.mp (hd hi)

end RandomTree.Supply
