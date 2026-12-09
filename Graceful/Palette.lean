import Graceful.PathFamily
import Graceful.Restriction

noncomputable section
namespace RandomTree.Placement
open Finset Function Slot Fractional
open scoped Classical
variable {N : ℕ} {U : Finset (Slot N)} {y : Draw N → Hue}

def tint : Slot N → Hue
  | parent _ => 0
  | _ => 1

def inRange : Slot N → Prop
  | diff d => d < N
  | _ => True

def encodes (hn : 0 < N) (U : Finset (Slot N)) (y : Draw N → Hue) :=
  ∀ i, i ∈ U ↔ inRange i ∧ y (draw hn i) = tint i

theorem draw_inj {hn : 0 < N} {i t : Slot N} (hi : inRange i) (ht : inRange t)
    (he : draw hn i = draw hn t) (hc : tint i = tint t) : i = t := by
  cases i <;> cases t <;> simp [inRange] at hi ht <;>
    simp [draw,tint,hi,ht] at he hc ⊢ <;> exact he

theorem entry_range (z : Triple N) (r : Role) : inRange (entry z r) := by
  have hl (a b : Fin N) : distLabel a b < N := (length a b).isLt
  fin_cases r <;> simp [entry,inRange,hl]

theorem entry_tint (z : Triple N) (r : Role) : tint (entry z r) = colour r := by
  fin_cases r <;> rfl

variable {hn : 0 < N}

theorem paths_iff (h : encodes hn U y) (z : Triple N) :
    z ∈ paths U ↔ Injective (index z) ∧ accepted y z := by
  have he : slots z ⊆ U ↔ accepted y z := by
    rw [slots,image_subset_iff]
    simp only [mem_univ,true_implies,accepted,h _,entry_range,true_and,at_draw,entry_tint]
  rw [paths,mem_filter,he]
  constructor
  · rintro ⟨_,ha,hi⟩
    refine ⟨?_,ha⟩
    intro r s hrs
    apply hi
    apply draw_inj (hn:=hn) (entry_range _ _) (entry_range _ _)
    · rw [at_draw,at_draw,hrs]
    rw [entry_tint,entry_tint,← ha r,← ha s,hrs]
  rintro ⟨hi,ha⟩
  refine ⟨mem_univ _,ha,?_⟩
  intro r s hrs
  apply hi
  rw [← at_draw hn z r,← at_draw hn z s,hrs]

def query (hn : 0 < N) (i : Slot N) (k : Key N) : ℝ :=
  if k.2 = draw hn i ∧ colour k.1 = tint i then 1 else 0

theorem query_entry {i : Slot N} (hi : inRange i) (z : Triple N) (r : Role) :
    query hn i (r,index z r) = if entry z r = i then 1 else 0 := by
  have hh : index z r = draw hn i ∧ colour r = tint i ↔ entry z r = i := by
    rw [← at_draw hn z r,← entry_tint z r]
    exact ⟨fun hh => draw_inj (entry_range _ _) hi hh.1 hh.2,fun he => by rw [he];simp⟩
  simp [query,hh]

theorem query_supported (h : encodes hn U y) (i : ↥U) : supported y (query hn i.val) := by
  intro r j hj
  apply if_neg
  rintro ⟨he,ht⟩
  change j = draw hn i.val at he
  exact hj (he ▸ ((h i.val).mp i.property).2.trans ht.symm)

theorem query_total (hn : 0 < N) (i : Slot N) : ∑ k, |query hn i k| ≤ 5 := by
  rw [Fintype.sum_prod_type]
  have hm (r : Role) : ∑ j : Draw N, |query hn i (r,j)| ≤ 1 := by
    by_cases he : colour r = tint i <;> simp [query,he,apply_ite abs]
  apply (sum_le_sum (fun r _ => hm r)).trans
  simp [Role]

theorem query_sum (h : encodes hn U y) (i : ↥U) (z : ↥(paths U)) :
    ∑ r, query hn i.val (r,index z.val r) = matrix (block U) z i := by
  simp only [query_entry ((h _).mp i.property).1,sum_boole]
  have hh : (univ.filter fun r => entry z.val r = i.val).card =
      if i.val ∈ slots z.val then 1 else 0 := by
    by_cases he : i.val ∈ slots z.val
    · rw [if_pos he]
      obtain ⟨r,_,hr⟩ := mem_image.mp he
      rw [← hr]
      have hid : (univ.filter fun s => entry z.val s = entry z.val r) = {r} := by
        ext s; simp [(legal z).2.eq_iff]
      rw [hid,card_singleton]
    rw [if_neg he]
    simp only [slots,mem_image,mem_univ,true_and,not_exists] at he
    rw [filter_eq_empty_iff.mpr (fun {_} _ => he _),card_empty]
  rw [hh]
  simp [matrix,Rounding.inc,block,within]

end RandomTree.Placement
