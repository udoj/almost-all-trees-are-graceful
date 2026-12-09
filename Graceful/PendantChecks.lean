import Std

/-! The periodic assignment for the largest edge lengths. -/
namespace Pendant.Table

/- A slot is specified by its end (true for the high end) and
its displacement. Only the first block has a separate row. -/

abbrev Col := Fin 28
abbrev Slot := Bool × Int
def L (c : Int) : Slot := (false,c)
def H (c : Int) : Slot := (true,c)

def row : Bool → List Slot
  | false =>
    [L 0, L 0, H 0, L 0, L 0, L 0, H 2, H 2, H 2, L 3, H 2, L 3, L 0, L 0,
     L 3, L 0, H 7, L 7, H 7, H 7, H 2, L 3, H 9, L 3, H 9, H 9, H 7, H 7]
  | true =>
    [H (-5), L 0, H 0, L 0, H (-5), L 0, L (-4), L 3, H 7, L 3, H 2, H 0, L 0, H 7,
     L (-4), H (-5), L (-4), H 2, L 7, H 0, H 7, H 9, L 7, L 10, L 7, H 9, L 7, H 9]
set_option maxRecDepth 10000

set_option maxHeartbeats 6000000

def ent (l : Bool) (i : Col) := (row l).getD i.val (L 0)
def second (l : Bool) (i : Col) : Slot :=
  (!(ent l i).1, (i.val : Int) - (ent l i).2)
def reserved (s : Bool) (r : Int) := r % 7 = 0 ∨ r % 7 = (if s then 2 else 3)
instance (s : Bool) (r : Int) : Decidable (reserved s r) := by
  unfold reserved; infer_instance

theorem local_bounds : ∀ l (i : Col),
    let c := ent l i
    let y := second l i;
    -6 ≤ c.2 ∧ c.2 ≤ 10 ∧ (l = false → 0 ≤ c.2) ∧
    reserved c.1 c.2 ∧ 0 ≤ y.2 ∧ y.2 < 21 ∧
    (reserved y.1 y.2 → l = false ∧ y = H 0 ∧ i.val = 0) ∧
    (l = false → y ≠ L 1) := by decide +kernel

theorem local_distinct : ∀ l (i k : Col),
    second l i = second l k → i = k := by decide +kernel

def later (j : Nat) := decide (j ≠ 0)
def centre (j : Nat) (i : Col) : Slot :=
  let c := ent (later j) i
  (c.1, 7*(j:Int)+c.2)
def tip (j : Nat) (i : Col) : Slot :=
  let y := second (later j) i
  (y.1, 21*(j:Int)+y.2)

theorem slots (j : Nat) (i : Col) :
    0 ≤ (centre j i).2 ∧ (centre j i).2 ≤ 7*(j:Int)+10 ∧
    21*(j:Int) ≤ (tip j i).2 ∧ (tip j i).2 < 21*(j:Int)+21 ∧
    (centre j i).1 ≠ (tip j i).1 ∧
    (centre j i).2 + (tip j i).2 = 28*(j:Int) + i.val := by
  have h := local_bounds (later j) i
  have hz : j = 0 → later j = false := by simp [later]
  have hn : 0 ≤ (centre j i).2 := by
    simp only [centre]; by_cases h0 : j = 0
    · have := h.2.2.1 (hz h0); omega
    · omega
  refine ⟨hn, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [centre]; omega
  · simp only [tip]; omega
  · simp only [tip]; omega
  · simp [centre, tip, second]
  · simp only [centre, tip, second]; omega

theorem distinct_tips (j k : Nat) (i r : Col)
    (h : tip j i = tip k r) : j = k ∧ i = r := by
  have h₁ := slots j i
  have h₂ := slots k r
  have he := congrArg Prod.snd h
  have hj : j = k := by omega
  subst k
  apply And.intro rfl
  apply local_distinct (later j)
  apply Prod.ext
  · have hh := congrArg Prod.fst h; exact hh
  · simp only [tip] at he; omega

theorem centre_residue (j : Nat) (i : Col) :
    reserved (centre j i).1 (centre j i).2 := by
  have h := (local_bounds (later j) i).2.2.2.1
  simp only [centre, reserved] at h ⊢
  omega

theorem overlap (j k : Nat) (i r : Col)
    (h : tip j i = centre k r) :
    j = 0 ∧ i.val = 0 ∧ tip j i = H 0 := by
  have hh := centre_residue k r
  rw [← h] at hh
  have hy : reserved (second (later j) i).1 (second (later j) i).2 := by
    simp only [tip, reserved] at hh ⊢
    omega
  obtain ⟨a,b,c⟩ := (local_bounds (later j) i).2.2.2.2.2.2.1 hy
  have hj : j = 0 := by simpa [later] using a
  refine ⟨hj,c,?_⟩
  unfold tip; rw [b, hj]; simp [H]

theorem avoids (j : Nat) (i : Col) :
    centre j i ≠ L 1 ∧ tip j i ≠ L 1 := by
  constructor
  · intro he
    have h := centre_residue j i
    rw [he] at h
    simp [reserved, L] at h
  · intro he
    have hb := slots j i
    have hs := congrArg Prod.snd he

    simp only [L] at hs
    have hj : j = 0 := by omega
    subst j
    apply (local_bounds false i).2.2.2.2.2.2.2 rfl
    simpa [tip, later] using he

/-- At each centre, the incident entries have distinct numbers in Fin 8. -/
def number (l : Bool) (i : Col) : Fin 8 :=
  let row : List (Fin 8) := if l then
    [0,0,0,1,1,2,0,3,3,4,3,1,3,4,1,2,2,4,4,2,5,5,5,5,6,6,7,7]
  else
    [7,6,7,5,4,3,7,6,5,7,4,6,2,1,5,0,7,7,6,5,3,4,7,3,6,5,4,3]
  row.getD i.val 0

private theorem numbered : ∀ l k (i r : Col),
    (ent l i).1 = (ent k r).1 → (ent l i).2 % 7 = (ent k r).2 % 7 →
    number l i = number k r →
    (k = true → (ent l i).2 ≤ (ent k r).2) ∧
    (l = k → (ent l i).2 = (ent k r).2 → i = r) := by decide +kernel

theorem centre_inj {j k : Nat} {i r : Col} (he : centre j i = centre k r)
    (hn : number (later j) i = number (later k) r) : j = k ∧ i = r := by
  have h := congrArg Prod.snd he
  simp only [centre] at h
  have hs : (ent (later j) i).1 = (ent (later k) r).1 := by
    have hh := congrArg Prod.fst he
    exact hh
  have hu : (ent (later j) i).2 % 7 = (ent (later k) r).2 % 7 := by omega
  obtain ⟨h₁,h₂⟩ := numbered _ _ _ _ hs hu hn
  have h₃ := (numbered _ _ _ _ hs.symm hu.symm hn.symm).1
  have hjk : j = k := by
    by_cases hj : j = 0
    · by_cases hk : k = 0
      · omega
      have := h₁ (by simp [later,hk])
      omega
    have := h₃ (by simp [later,hj])
    by_cases hk : k = 0
    · omega
    have := h₁ (by simp [later,hk])
    omega
  subst k
  exact ⟨rfl,h₂ rfl (by omega)⟩

theorem first_tip : tip 0 0 = H 0 := by decide +kernel

theorem unique_extension (j : Nat) (i : Col) :
    centre j i = H 0 ↔ j = 0 ∧ i = 2 := by
  by_cases hj : j = 0
  · subst j
    exact (show ∀ r : Col, centre 0 r = H 0 ↔ 0 = 0 ∧ r = 2 by decide +kernel) i
  have he := local_bounds (later j) i
  simp only [centre,H,Prod.mk.injEq]
  omega

def free : Bool → List Nat
  | false => [0,3,4,7,10,14,17]
  | true  => [0,2,7,8,9,14,16]

theorem free_bounds : ∀ s,
    (free s).length = 7 ∧ (free s).Nodup ∧
    (∀ i ∈ free s, i < 21) := by decide +kernel

theorem free_exact : ∀ s (r : Fin 21),
    (r.val ∈ free s ↔ ∀ i : Col, second true i ≠ (s,(r.val : Int))) := by
  decide +kernel

theorem sums : ∀ (r : Fin 21),
    ∃ x ∈ free false, ∃ y ∈ free true, (x+y)%21 = r.val := by
  decide +kernel

/- Actual integer labels corresponding to low and high slots. -/
def shift (p s : Bool) : Int := if p then (if s then 3 else 1) else 2
def label (p : Bool) (m : Int) (z : Slot) :=
  if z.1 then m - (shift p true + z.2) else shift p false + z.2

theorem length_formula (p : Bool) (m j : Nat) (i : Col) (hm : 4+28*j+i.val ≤ m) :
    ((label p m (centre j i)) - (label p m (tip j i))).natAbs =
      m - (4 + 28*j + i.val) := by
  have h := slots j i
  have hs : shift p true + shift p false = 4 := by cases p <;> decide
  have hc := h.2.2.2.2.1
  unfold label
  cases h₁ : (centre j i).1 <;> cases h₂ : (tip j i).1 <;>
    simp [h₁, h₂] at hc ⊢ <;> omega

theorem all_offsets (p : Bool) (m n k : Nat) (hn : 4+28*n ≤ m)
    (lo : 4 ≤ k) (hi : k < 4+28*n) :
    ∃ j < n, ∃ i : Col, 4+28*j+i.val = k ∧
      ((label p m (centre j i)) - (label p m (tip j i))).natAbs = m-k := by
  let j := (k-4)/28
  let i : Col := ⟨(k-4)%28, by omega⟩
  have e : 4+28*j+i.val = k := by unfold j i; simp; omega
  refine ⟨j, by omega, i, e, ?_⟩
  rw [length_formula _ _ _ _ (by omega), e]

theorem unique_offset (j k : Nat) (i r : Col)
    (h : 4+28*j+i.val = 4+28*k+r.val) : j = k ∧ i = r := by
  constructor
  · omega
  · apply Fin.ext; omega

/-- With m at least 56n + 40, labels used in different end intervals
    cannot coincide. This very loose inequality suffices in the paper. -/
def Inside (n : Nat) (z : Slot) := 0 ≤ z.2 ∧ z.2 ≤ 21*(n:Int)+10

theorem inside_block (j n : Nat) (i : Col) (hj : j < n) :
    Inside n (centre j i) ∧ Inside n (tip j i) := by
  have := slots j i
  unfold Inside
  omega

theorem label_range (p : Bool) (m n : Nat) (z : Slot)
    (hm : 56*n+40 ≤ m) (hz : Inside n z) :
    0 ≤ label p m z ∧ label p m z ≤ m := by
  unfold Inside at hz
  cases p <;> cases h : z.1 <;> simp [label, shift, h] <;> omega

theorem label_inj (p : Bool) (m n : Nat) (z z' : Slot)
    (hm : 56*n+40 ≤ m) (hz : Inside n z) (hz' : Inside n z')
    (h : label p m z = label p m z') : z = z' := by
  unfold Inside at hz hz'
  rcases z with ⟨s,t⟩
  rcases z' with ⟨s',t'⟩
  cases s <;> cases s' <;> cases p <;> simp [label, shift] at * <;> omega

theorem initial_disjoint (p : Bool) (m n : Nat) (z : Slot)
    (hm : 56*n+40 ≤ m) (hz : Inside n z) (hf : z ≠ L 1) :
    let a := label p m z
    a ≠ 0 ∧ a ≠ (if p then 2 else 3) ∧ a ≠ m ∧ a ≠ (m:Int)-1 ∧
      (if p then a ≠ (m:Int)-2 else a ≠ 1) := by
  unfold Inside at hz
  rcases z with ⟨s,t⟩
  cases s <;> cases p <;> simp [L, label, shift] at * <;> omega

end Pendant.Table

