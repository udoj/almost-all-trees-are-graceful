import Graceful.Profiles

noncomputable section
namespace RandomTree
open Finset
open scoped Classical
variable {N : ℕ} {F W : Finset (Slot N)} {P : Bag N} {t l : ℕ}

def CanOmit (P : Bag N) (F : Finset (Slot N)) (l : ℕ) : Prop :=
  ∀ B ⊆ F, B.card = l → Tiled (P + bag (F \ B))

def Ready (P : Bag N) (F : Finset (Slot N)) (l : ℕ) : Prop :=
  ∀ B ⊆ F, (∀ j, profile B j = quota l j) → Tiled (P + bag (F \ B))

theorem ready_of_parts {U : Fin 3 → Bag N}
    (h : ∀ j, CanOmit (U j) (group F j) (quota l j)) :
    Ready (∑ j, U j) F l := by
  intro B hb hc
  rw [← bag_groups (F \ B),← sum_add_distrib]
  apply Tiled.sum
  intro j _
  have he : group (F \ B) j = group F j \ group B j := by
    ext v
    simp only [group,mem_filter,mem_sdiff]
    tauto
  rw [he]
  apply h j _ _ (hc j)
  intro v hv
  obtain ⟨hm,ht⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hb hm,ht⟩

theorem spend {I : Type} (s : Finset I) (g : I → Bag N)
    {B : Finset (Slot N)} {H : Bag N} (hb : B ⊆ F) (ht : Tiled (H + bag B))
    (k : ℕ) (hk : 0 < k)
    (h : ∀ C ⊆ F, C.card < B.card + k*s.card → ∀ i ∈ s,
      ∃ Z ⊆ F \ C, Z.card = k ∧ Tiled (g i + bag Z)) :
    ∃ C ⊆ F, C.card = B.card + k*s.card ∧ Tiled ((∑ i ∈ s, g i) + (H + bag C)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨B,hb,by simp,by simpa using ht⟩
  | @insert i s hi ih =>
    rw [card_insert_of_not_mem hi,mul_add,mul_one] at h ⊢
    obtain ⟨C,hc,hsize,hc'⟩ := ih (fun c h' h'' j hj =>
      h c h' (by omega) j (mem_insert_of_mem hj))
    obtain ⟨Z,hz,hk',hz'⟩ := h C hc (by omega) i (mem_insert_self _ _)
    have hd : Disjoint C Z :=
      disjoint_left.mpr (fun _ hc hz' => (mem_sdiff.mp (hz hz')).2 hc)
    refine ⟨C ∪ Z,union_subset hc (hz.trans sdiff_subset),?_,?_⟩
    · rw [card_union_of_disjoint hd,hk',hsize,add_assoc]
    rw [bag_of_disjoint hd,sum_insert hi]
    convert hc'.add hz' using 1
    ac_rfl

def Available (F W : Finset (Slot N)) (l : ℕ) : Prop :=
  (∀ C ⊆ F, C.card < 4*W.card → ∀ s ∈ W,
    ∃ Z ⊆ F \ C, Z.card = 4 ∧ Tiled (unitSlot s + bag Z)) ∧
  (∀ C ⊆ F, C.card < 5*l → ∃ Z ⊆ F \ C, Z.card = 5 ∧ Tiled (bag Z))

theorem absorb (hr : Ready P F l) (hw : ∀ j, profile W j = quota t j)
    (hl : 4*t ≤ l) (ha : Available F W l) :
    Tiled (bag W + (P + bag F)) := by
  have hsize : W.card = 5*t := by
    have := group_profile W
    simp [hw,quota] at this
    omega
  have h0 : Tiled ((0:Bag N) + bag ∅) := by simpa [bag] using (@Tiled.empty N)
  obtain ⟨B,hb,hb',ht⟩ := spend W unitSlot (empty_subset F) h0 4 (by decide)
    (by simpa only [card_empty,zero_add] using ha.1)
  simp only [card_empty,zero_add,hsize] at hb'
  change Tiled (bag W + (0 + bag B)) at ht
  rw [zero_add] at ht
  have htotal : B.card + 5*(range (l-4*t)).card = 5*l := by rw [card_range];omega
  have hpay : ∀ C ⊆ F, C.card < B.card + 5*(range (l-4*t)).card →
      ∀ i ∈ range (l-4*t), ∃ Z ⊆ F \ C, Z.card = 5 ∧ Tiled ((0:Bag N) + bag Z) := by
    intro C hc h' _ _
    rw [htotal] at h'
    simpa only [zero_add] using ha.2 C hc h'
  obtain ⟨C,hc,hc',hc''⟩ := spend (range (l-4*t)) (fun _ => 0) hb ht 5 (by decide) hpay
  rw [htotal] at hc'
  simp only [sum_const_zero,zero_add] at hc''
  have hr' := hr C hc (hc''.balance hw hc')
  have he : bag F = bag (F \ C) + bag C := (sum_sdiff hc).symm
  rw [he]
  convert hc''.add hr' using 1
  ac_rfl

end RandomTree
