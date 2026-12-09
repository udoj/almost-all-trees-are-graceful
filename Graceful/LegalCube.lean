import Graceful.Interval

/-! The flat part of the interval weights. Fixing the first edge
leaves a one-dimensional list of possible last labels. -/
noncomputable section
namespace RandomTree.Screen
open Finset Function Slot Placement
open scoped Classical
variable {N K d : ℕ} {a x y : Fin N}

def edgeOK (K : ℕ) (x a : Fin N) := 0 < distLabel x a ∧ distLabel x a ≤ N-1-K
def good3 (K : ℕ) (x a y : Fin N) :=
  edgeOK K x a ∧ edgeOK K x y ∧ distLabel x a ≠ distLabel x y

theorem flip_dist (x a : Fin N) : distLabel x a = distLabel a x := by
  unfold distLabel
  omega

theorem good3.swap (h : good3 K x a y) : good3 K x y a := ⟨h.2.1,h.1,h.2.2.symm⟩

theorem diff_domain : diff d ∈ domain N K ↔ 1 ≤ d ∧ d ≤ N-1-K := by
  simp [domain]

theorem cube_iff (z : Triple N) :
    good3 K z.2.1 z.1 z.2.2 ↔ Injective (index z) ∧ slots z ⊆ domain N K := by
  obtain ⟨a,x,y⟩ := z
  change good3 K x a y ↔ _
  constructor
  · intro h
    obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅⟩ := h
    have ha : a ≠ x := by unfold distLabel at h₁;omega
    have hb : x ≠ y := by unfold distLabel at h₃;omega
    have hc : a ≠ y := by intro he;exact h₅ (by rw [he])
    have hd : length a x ≠ length x y := by
      intro he
      exact h₅ ((flip_dist x a).trans (congrArg Fin.val he))
    constructor
    · intro r s
      fin_cases r <;> fin_cases s <;> simp [index,ha,hb,hc,hd,ha.symm,hb.symm,hc.symm,hd.symm]
    intro i hi
    obtain ⟨r,_,rfl⟩ := mem_image.mp hi
    rw [flip_dist] at h₁ h₂
    fin_cases r <;> simp [entry,domain,h₁,h₂,h₃,h₄,show 1 ≤ distLabel a x from h₁,
      show 1 ≤ distLabel x y from h₃]
  rintro ⟨hi,hs⟩
  have hl (r : Role) : entry (a,x,y) r ∈ domain N K := hs (mem_image_of_mem _ (mem_univ _))
  have hh : edgeOK K x a := by
    unfold edgeOK
    rw [flip_dist]
    exact diff_domain.mp (hl 3)
  refine ⟨hh,diff_domain.mp (hl 4),?_⟩
  intro he
  have hx : index (a,x,y) 3 = index (a,x,y) 4 := by
    change (true,length a x) = (true,length x y)
    exact Prod.ext rfl (Fin.ext ((flip_dist a x).trans he))
  exact (by decide : (3:Role) ≠ 4) (hi hx)

theorem alternatives (x : Fin N) (d : ℕ) :
    (univ.filter (fun y => edgeOK K x y ∧ distLabel x y ≠ d)).card + (2*K+5) ≥ N := by
  let bad := univ.filter (fun y : Fin N => ¬(edgeOK K x y ∧ distLabel x y ≠ d))
  let A := nearEnds N K
  let B := ({x.val, x.val+d, x.val-d} : Finset ℕ)
  have hb : B.card ≤ 3 := by
    refine (card_insert_le _ _).trans ?_
    have hh := card_insert_le (x.val+d) ({x.val-d} : Finset ℕ)
    rw [card_singleton] at hh
    omega
  have hh : bad ⊆ A ∪ (univ.filter fun y : Fin N => y.val ∈ B) := by
    intro y hy
    have hy' := (mem_filter.mp hy).2
    simp only [edgeOK,distLabel] at hy'
    simp only [A,nearEnds,B,mem_union,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    omega
  have hx : (univ.filter fun y : Fin N => y.val ∈ B).card ≤ B.card :=
    card_le_card_of_injOn Fin.val (fun _ h => (mem_filter.mp h).2) Fin.val_injective.injOn
  have ha := nearEnds_size N K
  have ht := (card_le_card hh).trans (card_union_le _ _)
  have htot := filter_card_add_filter_neg_card_eq_card
    (s:=univ) (fun y : Fin N => edgeOK K x y ∧ distLabel x y ≠ d)
  rw [card_univ,Fintype.card_fin] at htot
  unfold bad A at ht
  omega

end RandomTree.Screen
