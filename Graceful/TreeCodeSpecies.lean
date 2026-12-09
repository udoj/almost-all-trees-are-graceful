import Graceful.ShapeSpecies

/-! A concrete model of the species of finite rooted unordered trees.
Each multiset of children is represented by one fixed list. -/
noncomputable section
namespace RandomTree.Shapes
open Finset Function
open scoped Classical
namespace RawTree

/-- First child and remaining children, with a terminal for the empty list. -/
inductive Raw where
  | nil : Raw
  | cons : Raw → Raw → Raw

def node : List Raw → Raw
  | [] => .nil
  | x :: xs => .cons x (node xs)

def unpack : Raw → List Raw
  | .nil => []
  | .cons x xs => x :: unpack xs

theorem unpack_node (s : List Raw) : unpack (node s) = s := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp only [node, unpack, ih]

def weight : Raw → ℕ
  | .nil => 1
  | .cons x xs => weight x + weight xs

theorem weight_node (s : List Raw) : weight (node s) = (s.map weight).sum + 1 := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp only [node, weight, ih, List.map_cons, List.sum_cons, Nat.add_assoc]

def join (m : Multiset Raw) := node m.toList

theorem join_inj : Injective join := by
  intro a b he
  have h : a.toList = b.toList := (show LeftInverse unpack node from unpack_node).injective he
  simpa only [Multiset.coe_toList] using congrArg (fun l : List Raw => (l : Multiset Raw)) h

theorem weight_join (m : Multiset Raw) : weight (join m) = (m.map weight).sum + 1 := by
  unfold join
  rw [weight_node,←Multiset.sum_coe,←Multiset.map_coe,Multiset.coe_toList]

inductive Valid : Raw → Prop
  | join {m : Multiset Raw} : (∀ v ∈ m, Valid v) → Valid (RawTree.join m)

def Code := {a // Valid a}

def mk (m : Multiset Code) : Code :=
  ⟨join (m.map Subtype.val),Valid.join (by
    intro v hv
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hv
    exact x.property)⟩

theorem mk_bij : Bijective mk := by
  constructor
  · intro m n h
    exact Multiset.map_injective Subtype.val_injective
      (join_inj (congrArg (fun x : Code => x.val) h))
  rintro ⟨x,hx⟩
  cases hx with
  | @join m h =>
    let f : {v // v ∈ m} → Code := fun v => ⟨v.val,h _ v.property⟩
    refine ⟨m.attach.map f,Subtype.ext ?_⟩
    change join ((m.attach.map f).map Subtype.val) = join m
    rw [Multiset.map_map]
    exact congrArg join m.attach_map_val

def kids := (Equiv.ofBijective mk mk_bij).symm

def size (x : Code) := weight x.val

theorem size_eq (x : Code) : size x = ((kids x).map size).sum + 1 := by
  obtain ⟨m,rfl⟩ := mk_bij.surjective x
  have he : kids (mk m) = m := kids.apply_symm_apply _
  rw [he]
  change weight (join (m.map Subtype.val)) = _
  rw [weight_join,Multiset.map_map]
  rfl

theorem pos (x : Code) : 0 < size x := by rw [size_eq];omega

theorem card_le (m : Multiset Code) : m.card ≤ (m.map size).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons,Multiset.map_cons,Multiset.sum_cons]
    have := pos a
    omega

def box : ℕ → Finset Code
  | 0 => ∅
  | n+1 => (((n • (box n).val).powerset.toFinset.image kids.symm).filter fun x => size x ≤ n+1)

theorem cover {n : ℕ} {x : Code} : x ∈ box n ↔ size x ≤ n := by
  induction n generalizing x with
  | zero => simp [box,(pos x).ne']
  | succ n ih =>
    rw [box,mem_filter]
    refine ⟨And.right,fun hx => ⟨?_,hx⟩⟩
    refine mem_image.mpr ⟨kids x,Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr ?_),
      kids.symm_apply_apply _⟩
    rw [Multiset.le_iff_count]
    rw [size_eq] at hx
    intro a
    rw [Multiset.count_nsmul]
    by_cases ha : a ∈ kids x
    · have ht := Multiset.single_le_sum (fun y _ => Nat.zero_le y)
        (size a) (Multiset.mem_map_of_mem size ha)
      have hm : a ∈ (box n).val := ih.mpr (by omega)
      have hc := (Multiset.count_le_card a _).trans (card_le (kids x))
      exact le_trans (by omega : (kids x).count a ≤ n)
        (Nat.le_mul_of_pos_right _ (Multiset.count_pos.mpr hm))
    rw [Multiset.count_eq_zero.mpr ha]
    exact Nat.zero_le _

end RawTree
abbrev TreeCode := RawTree.Code
def treeSpecies : Species TreeCode where
  kids := RawTree.kids
  size := RawTree.size
  size_eq := RawTree.size_eq
  box := RawTree.box
  mem_box := RawTree.cover
end RandomTree.Shapes
