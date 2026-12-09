import Graceful.ListCentres
import Graceful.BridgeCounts
import Graceful.LabelComparisons

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

variable {i t : ↥U} {k d : ℕ}

def kind (b : Bool) : Fin 3 := if b then 1 else 0

theorem site_part (b : Bool) (x : Label m) : part (site b x) = kind b := by cases b <;> rfl

theorem central_site {u : Slot (m+1)} {b : Bool} (hu : part u = kind b) (hc : central m u) :
    ∃ a, u = site b a ∧ Reserve.Central a := by
  cases u <;> cases b <;> simp [central,part,kind,site] at hu hc ⊢ <;> exact hc

theorem regular_site {x : Label m} {b : Bool} (hi : i.val = site b x) : i ∈ regular U := by
  cases b <;> simp [regular,hi,site,largeDiff]

theorem common_site (h : labelLinks U k) (hp : Plenty U k) {x : Label m} {b : Bool}
    (hi : i.val = site b x) (ht : t ∈ centres U (part i.val)) :
    k ≤ (common (regular U) k i t).card := by
  rw [hi,site_part] at ht
  obtain ⟨t',ht',_⟩ := central_site (mem_filter.mp ht).2.1 (mem_filter.mp ht).2.2
  let S := centres U (kind b)
  have hh : k ≤ (S \ {i,t}).card := by
    have h1 : ({i,t} : Finset ↥U).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    have h2 := le_card_sdiff ({i,t} : Finset ↥U) S
    have h3 : k+8 ≤ S.card := hp _
    omega
  apply hh.trans
  apply card_le_card
  intro u hu
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hu
  obtain ⟨y,hy,hc⟩ := central_site (mem_filter.mp h1).2.1 (mem_filter.mp h1).2.2
  simp only [mem_insert,mem_singleton] at h2
  have hx : x ≠ y := by
    rintro rfl
    exact h2 (.inl (Subtype.ext (hy.trans hi.symm)))
  have ht0 : t' ≠ y := by
    rintro rfl
    exact h2 (.inr (Subtype.ext (hy.trans ht'.symm)))
  exact mem_filter.mpr ⟨regular_site hy,h b x y hx hc i u hi hy,h b t' y ht0 hc t u ht' hy⟩

theorem common_diff (h : diffLinks U k) (hb : bridges U k)
    (hd : small m d) (hi : i.val = diff d) (ht : t ∈ centres U (part i.val)) :
    k ≤ (common (regular U) k i t).card := by
  obtain ⟨h1,h2⟩ := (mem_filter.mp ht).2
  rw [hi] at h1
  have ha : ∃ e, t.val = diff e ∧ small m e := by
    cases he : t.val <;> rw [he] at h1 h2 <;> simp [part] at h1 ⊢
    exact h2
  obtain ⟨e,he,he'⟩ := ha
  obtain ⟨S,hs,hS⟩ := hb d e hd he'
  refine hs.trans (choose_many _ (fun u => number u.val) ?_)
  intro s hss
  obtain ⟨hu,hd',het,ht'⟩ := hS s hss
  let v : ↥U := ⟨diff s,ht' (by simp [bridge])⟩
  have hv : v ∈ regular U := by
    have hh := hu.2
    simp [regular,v,largeDiff,hh]
  exact ⟨v,mem_filter.mpr ⟨hv,h d s hd hu hd' (ht' (by simp [bridge])) i v hi rfl,
    h e s he' hu het (ht' (by simp [bridge])) t v he rfl⟩,rfl⟩

theorem all_common (hl : labelLinks U k) (hp : Plenty U k) (hd : diffLinks U k)
    (hb : bridges U k) (hi : i ∈ regular U) (hU : U ⊆ Screen.domain (m+1) K)
    (ht : t ∈ centres U (side U i)) : k ≤ (common (regular U) k i t).card := by
  cases he : i.val with
  | parent x => exact common_site hl hp (b:=false) (x:=x) he ht
  | pos x => exact common_site hl hp (b:=true) (x:=x) he ht
  | diff d =>
    have hh := (mem_filter.mp hi).2
    simp [he,largeDiff] at hh
    exact common_diff hd hb ⟨(within_domain hU he).1,hh⟩ he ht

end RandomTree.Supply
