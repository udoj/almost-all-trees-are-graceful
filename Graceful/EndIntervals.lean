import Graceful.TilingLimit

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

variable {x : Index m → Hue} {A P : Finset (Label m)} {D : Finset ℕ} {ρ : ℝ}

def originalA (x : Index m → Hue) := univ.filter fun i => x (false,i) = 0
def originalP (x : Index m → Hue) := univ.filter fun i => x (false,i) = 1
def originalD (K : ℕ) (x : Index m → Hue) :=
  (Icc 1 (m-K)).filter fun d => x (true,lab m d) = 1

def changes {α : Type} [DecidableEq α] (S T : Finset α) := (S \ T) ∪ (T \ S)
def low (t : ℕ) (S : Finset (Label m)) := S.filter fun i => i.val ≤ t
def high (t : ℕ) (S : Finset (Label m)) := S.filter fun i => m-i.val ≤ t
def top (m t : ℕ) (D : Finset ℕ) := D.filter fun d => m-d ≤ t

def EndBounds (K : ℕ) (ρ : ℝ) (A P : Finset (Label m)) (D : Finset ℕ) :=
  ∀ t, K ≤ t → t ≤ m →
    ((low t A).card:ℝ) ≤ ρ*t ∧ ((high t A).card:ℝ) ≤ ρ*t ∧
    ((low t P).card:ℝ) ≤ ρ*t ∧ ((high t P).card:ℝ) ≤ ρ*t ∧
    ((top m t D).card:ℝ) ≤ ρ*t

def Error (K : ℕ) (ρ : ℝ) (A P : Finset (Label m)) (D : Finset ℕ) (x : Index m → Hue) :=
  EndBounds K ρ (changes A (originalA x)) (changes P (originalP x))
    (changes D (originalD K x))

def changed (K : ℕ) (A P : Finset (Label m)) (D : Finset ℕ) :=
  univ.filter fun i : Index m =>
    ¬live K i ∨ if i.1 then i.2.val ∈ D else i.2 ∈ A ∪ P

def indices (A : Finset (Label m)) (D : Finset ℕ) :=
  A.image (fun i => (false,i)) ∪ D.image (fun d => (true,lab m d))

theorem indices_card (A : Finset (Label m)) (D : Finset ℕ) :
    (indices A D).card ≤ A.card + D.card :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem full_count (A P : Finset (Label m)) (D : Finset ℕ) :
    ((changed K A P D).filter (live K)).card ≤ A.card+P.card+D.card := by
  refine (card_le_card (t:=indices (A ∪ P) D) ?_).trans
    ((indices_card _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  intro i hi
  obtain ⟨hi,hl⟩ := mem_filter.mp hi
  have ht := (mem_filter.mp hi).2.resolve_left (not_not.mpr hl)
  rcases i with ⟨b,u⟩
  cases b
  · exact mem_union_left _ (mem_image.mpr ⟨u,ht,rfl⟩)
  exact mem_union_right _ (mem_image.mpr ⟨u.val,ht,by simp [lab_same]⟩)

theorem ends_count (A P : Finset (Label m)) (D : Finset ℕ) (t : ℕ) :
    (editsAt K t (changed K A P D)).card ≤
      (low t A).card+(high t A).card+((low t P).card+(high t P).card)+(top m t D).card := by
  let S := (low t A ∪ high t A) ∪ (low t P ∪ high t P)
  refine (card_le_card (t:=indices S (top m t D)) ?_).trans
    ((indices_card _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))) le_rfl))
  intro i hi
  obtain ⟨hi,hl,hd⟩ := mem_filter.mp hi
  have ht := (mem_filter.mp hi).2.resolve_left (not_not.mpr hl)
  rcases i with ⟨b,u⟩
  cases b
  · refine mem_union_left _ (mem_image.mpr ⟨u,?_,rfl⟩)
    change u ∈ A ∪ P at ht
    simp only [S,low,high,mem_union,mem_filter] at ht ⊢
    have hu : u.val ≤ t ∨ m-u.val ≤ t := by simpa [Placement.depth,min_le_iff] using hd
    tauto
  refine mem_union_right _ (mem_image.mpr ⟨u.val,mem_filter.mpr ⟨ht,?_⟩,by simp [lab_same]⟩)
  simpa [Placement.depth] using hd

theorem EndBounds.sparse (h : EndBounds K ρ A P D) (hk : K ≤ m) (hr : 0 < ρ) :
    SparseEdits K ρ (changed K A P D) := by
  have hh := h m hk le_rfl
  have ha (Z : Finset (Label m)) : low m Z = Z :=
    filter_true_of_mem fun i _ => Nat.le_of_lt_succ i.isLt
  have hd : top m m D = D := filter_true_of_mem fun _ _ => Nat.sub_le _ _
  rw [ha,ha,hd] at hh
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (full_count (K:=K) A P D)
  rw [Nat.cast_add,Nat.cast_add] at hu
  have hf : (((changed K A P D).filter (live K)).card:ℝ) ≤ 3*ρ*m := by linarith only [hh,hu]
  refine ⟨by simpa using hf,?_⟩
  intro t ht
  by_cases hm : t ≤ m
  · have hc := Nat.cast_le (α:=ℝ) |>.mpr (ends_count (K:=K) A P D t)
    simp only [Nat.cast_add] at hc
    linarith only [hc,h t ht hm]
  have hs : editsAt K t (changed K A P D) ⊆ (changed K A P D).filter (live K) :=
    fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans (hf.trans ?_)
  linarith only [mul_le_mul_of_nonneg_left
    (Nat.cast_le (α:=ℝ) |>.mpr (le_of_not_ge hm)) hr.le,show 0 ≤ ρ*m by positivity]

end RandomTree.Supply
