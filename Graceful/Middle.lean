import Graceful.Greedy
import Graceful.Trials

/-! A common reserve in the middle half of the label interval. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function Placement Colour
open scoped Classical
variable {N K : ℕ} {B : Finset (Fin N)} {x : Fin N}

def middle (N : ℕ) := univ.filter fun v : Fin N => N ≤ 4*v.val ∧ 4*v.val ≤ 3*N

def clean (B : Finset (Fin N)) :=
  (middle N).filter fun x => x ∉ B ∧ Set.InjOn (distLabel x) ↑B

def openPos (y : Draw N → Hue) := (middle N).filter fun x => y (false,x) = 1

def openDiff (y : Draw N → Hue) :=
  (univ.filter (fun d : Fin N => 0 < d.val ∧ 4*d.val ≤ 3*N ∧ y (true,d) = 1)).image Fin.val

theorem middle_size (N : ℕ) : N/4 ≤ (middle N).card := by
  let f : Fin (N/4) → Fin N := fun i => ⟨N/4+1+i.val,by omega⟩
  have h : (univ : Finset (Fin (N/4))).card ≤ (middle N).card := by
    apply card_le_card_of_injOn f
    · intro i _
      exact mem_filter.mpr ⟨mem_univ _,by dsimp [f];constructor <;> omega⟩
    intro i _ j _ he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  simpa using h

theorem midpoint (a b x : Fin N) (h : a ≠ b) (he : distLabel x a = distLabel x b) :
    (a.val+b.val)/2 = x.val := by
  have hn : a.val ≠ b.val := fun hh => h (Fin.ext hh)
  unfold distLabel at he
  omega

theorem clean_size (B : Finset (Fin N)) :
    N/4 ≤ (clean B).card + B.card + B.card*B.card := by
  let M := (B ×ˢ B).image (fun ab => (ab.1.val + ab.2.val)/2)
  have hM : M.card ≤ B.card*B.card := card_image_le.trans (card_product _ _).le
  have hs : (middle N).image Fin.val ⊆ (clean B).image Fin.val ∪ B.image Fin.val ∪ M := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    by_cases hb : x ∈ B
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hb))
    by_cases hi : Set.InjOn (distLabel x) ↑B
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,hb,hi⟩)))
    unfold Set.InjOn at hi
    push_neg at hi
    obtain ⟨a,ha,b,hb',he,hn⟩ := hi
    exact mem_union_right _ (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb'⟩,midpoint a b x hn he⟩)
  have h := card_le_card hs
  rw [card_image_of_injective _ Fin.val_injective] at h
  exact (middle_size _).trans (h.trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) hM)))

def queries (B : Finset (Fin N)) (x : Fin N) : Finset (Draw N) :=
  insert (false,x) (B.image fun a => (true,Placement.length x a))

def reserveTest (B : Finset (Fin N)) : Test (Draw N) Hue (Fin N) where
  slots := queries B
  want := fun _ _ => 1
  weight x := if x ∈ clean B then 1 else 0

theorem accepted_clean {y : Draw N → Hue} (hx : x ∈ clean B)
    (hy : ∀ i ∈ queries B x, y i = 1) :
    x ∈ candidates (openPos y) (openDiff y) B := by
  obtain ⟨hm,hn,hi⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm,hy _ (mem_insert_self _ _)⟩,?_,hi⟩
  intro a ha
  have he : y (true,Placement.length x a) = 1 :=
    hy _ (mem_insert_of_mem (mem_image_of_mem _ ha))
  have hh : x.val ≠ a.val := fun he' => hn ((Fin.ext he').symm ▸ ha)
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hm).2
  refine mem_image.mpr ⟨Placement.length x a,mem_filter.mpr ⟨mem_univ _,?_,?_,he⟩,rfl⟩ <;>
    unfold Placement.length distLabel <;> dsimp <;> omega

theorem reserve_score (B : Finset (Fin N)) (y : Draw N → Hue) :
    Colour.score (reserveTest B) y ≤ ((candidates (openPos y) (openDiff y) B).card:ℝ) := by
  rw [show ((candidates (openPos y) (openDiff y) B).card:ℝ) =
    ∑ x : Fin N, if x ∈ candidates (openPos y) (openDiff y) B then (1:ℝ) else 0 by simp]
  apply sum_le_sum
  intro x _
  simp only [reserveTest,hit]
  split
  next hx =>
    split
    next hy => rw [if_pos (accepted_clean hx hy)];norm_num
    split <;> norm_num
  split <;> split <;> norm_num

end RandomTree.Prune
