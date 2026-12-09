import Graceful.Palette
import Graceful.Lists

/-! A choice of auxiliary resources is made from a linear number of
rows. Each random coordinate occurs in at most five rows. -/
noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Colour Slot Real Filter
open scoped Classical Topology

abbrev Row (N : ℕ) := Fin (N/100)
abbrev Task (N : ℕ) := Finset (Slot N) → Prop

variable {N : ℕ} {hn : 0 < N} {S : Row N → Finset (Slot N)} {k : ℕ}

def uses (hn : 0 < N) (S : Row N → Finset (Slot N)) (i : Draw N) :=
  univ.filter fun t => i ∈ (S t).image (draw hn)

def Light (hn : 0 < N) (S : Row N → Finset (Slot N)) (k : ℕ) :=
  (∀ t, (S t).card ≤ k) ∧ ∀ i, (uses hn S i).card ≤ k

theorem light_empty (hn : 0 < N) : Light hn (fun _ => ∅) 0 := by simp [Light,uses]

theorem Light.adjoin (h : Light hn S k) {f : Row N → Slot N}
    (hi : Injective (draw hn ∘ f)) : Light hn (fun t => insert (f t) (S t)) (k+1) := by
  refine ⟨fun t => (card_insert_le _ _).trans (Nat.add_le_add_right (h.1 t) 1),?_⟩
  intro i
  let U := univ.filter fun t => draw hn (f t) = i
  have hu : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro t ht u hu
    exact hi ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm)
  refine le_trans (card_le_card (t:=(uses hn S i) ∪ U) ?_) ((card_union_le _ _).trans
    (Nat.add_le_add (h.2 i) hu))
  intro t ht
  have hv := (mem_filter.mp ht).2
  simp only [image_insert,mem_insert] at hv
  exact mem_union.mpr (hv.elim (fun e => .inr (mem_filter.mpr ⟨mem_univ _,e.symm⟩))
    (fun e => .inl (mem_filter.mpr ⟨mem_univ _,e⟩)))

theorem Light.weaken (h : Light hn S k) {l : ℕ} (hl : k ≤ l) : Light hn S l :=
  ⟨fun t => (h.1 t).trans hl,fun i => (h.2 i).trans hl⟩

def Safe : Slot N → Prop
  | parent a | pos a => N ≤ 10*a.val ∧ 10*a.val ≤ 9*N
  | diff d => 0 < d ∧ 10*d ≤ 9*N

def Coherent (hn : 0 < N) (s : Finset (Slot N)) :=
  ∀ a ∈ s, ∀ b ∈ s, draw hn a = draw hn b → tint a = tint b

def Samples (hn : 0 < N) (P : Task N) :=
  ∃ S : Row N → Finset (Slot N), Light hn S 5 ∧
    ∀ t, P (S t) ∧ (∀ i ∈ S t, Safe i) ∧ Coherent hn (S t)

def available (hn : 0 < N) (y : Draw N → Hue) (i : Slot N) :=
  Safe i ∧ y (draw hn i) = tint i

def Enough (hn : 0 < N) (P : Task N) (m : ℕ) (y : Draw N → Hue) :=
  ∀ B : Finset (Slot N), B.card ≤ m →
    ∃ Z, P Z ∧ ∀ i ∈ Z, available hn y i ∧ i ∉ B

def shade (hn : 0 < N) (s : Finset (Slot N)) (j : Draw N) : Hue :=
  if h : ∃ i ∈ s, draw hn i = j then tint h.choose else 1

theorem shade_eq {s : Finset (Slot N)} {i : Slot N} (hc : Coherent hn s) (hi : i ∈ s) :
    shade hn s (draw hn i) = tint i := by
  have hh : ∃ u ∈ s, draw hn u = draw hn i := ⟨i,hi,rfl⟩
  rw [shade,dif_pos hh]
  exact hc _ hh.choose_spec.1 i hi hh.choose_spec.2

def check (hn : 0 < N) (S : Row N → Finset (Slot N)) : Test (Draw N) Hue (Row N) where
  slots t := (S t).image (draw hn)
  want t := shade hn (S t)
  weight _ := 1

theorem row_exposure (h : Light hn S 5) (i : Draw N) :
    exposure (check hn S) i ≤ 5 := by
  have hu : ((uses hn S i).card : ℝ) ≤ 5 := by exact_mod_cast h.2 i
  simp only [exposure,check,abs_one,sum_boole]
  exact hu

theorem rows_survive {P : Task N} {m : ℕ} {y : Draw N → Hue} (h : Light hn S 5)
    (hs : ∀ t, P (S t) ∧ (∀ i ∈ S t, Safe i) ∧ Coherent hn (S t))
    (hy : 5*(m:ℝ) < Colour.score (check hn S) y) : Enough hn P m y := by
  intro B hb
  let D := B.biUnion fun i => uses hn S (draw hn i)
  have hd : D.card ≤ 5*m := by
    refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => 5) (fun i _ => h.2 _)).trans ?_)
    simpa [mul_comm] using Nat.mul_le_mul_left 5 hb
  by_contra hh
  have hs' : Colour.score (check hn S) y ≤ (D.card:ℝ) := by
    rw [show (D.card:ℝ) = ∑ t : Row N, if t ∈ D then (1:ℝ) else 0 by simp]
    apply sum_le_sum
    intro t _
    simp only [check,hit,one_mul]
    split
    next ht =>
      have hu : t ∈ D := by
        by_contra hn'
        apply hh
        refine ⟨S t,(hs t).1,fun i hi => ⟨⟨(hs t).2.1 i hi,?_⟩,?_⟩⟩
        · exact (ht _ (mem_image_of_mem _ hi)).trans (shade_eq (hs t).2.2 hi)
        · exact fun hi' => hn' (mem_biUnion.mpr ⟨i,hi',mem_filter.mpr
            ⟨mem_univ _,mem_image_of_mem _ hi⟩⟩)
      simp [hu]
    split <;> norm_num
  exact not_le_of_gt hy (hs'.trans (by exact_mod_cast hd))

end RandomTree.Reserve
