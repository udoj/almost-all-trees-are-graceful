import Graceful.Absorption

noncomputable section
namespace RandomTree.Reserve
open Finset
open scoped Classical
variable {N : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- Choose the incidence graph first. Every realization by switches works
for all the allowed omissions, with no dependence on which slots go missing. -/
theorem universal_reserve (R Q : Finset W) (l : ℕ) (hp : R ∪ Q = univ)
    (hd : Disjoint R Q) (hr : 2*Q.card ≤ R.card) (hq : 1 ≤ Q.card) (hl : 2*l ≤ Q.card)
    (slot : W → Slot N) (hin : Function.Injective slot) :
    let n := R.card + Q.card - l
    ∃ t : Fin n → Finset W, (∑ i, (t i).card) ≤ 96*n ∧
    ∀ (H : Fin n → W → Bag N) (U : Fin n → Bag N),
    (∀ i, ∀ w ∈ t i, Flexible (H i w) (U i + unitSlot (slot w))) →
    CanOmit (privateSlots t H U + bag (R.image slot)) (Q.image slot) l := by
  obtain ⟨t,ht,hu⟩ := flexible_reserve (N:=N) R Q l hp hd hr hq hl
  refine ⟨t,ht,?_⟩
  intro H U hh B hb hsize
  let Z := Q.filter (fun w => slot w ∈ B)
  have hz : Z ⊆ Q := filter_subset _ _
  have he : Z.image slot = B := by
    ext s
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hw).2
    intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (hb h)
    exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,h⟩,rfl⟩
  have hc : Z.card = l := by rw [← card_image_of_injective _ hin,he,hsize]
  have hu' := hu H U (fun w => unitSlot (slot w)) hh Z hz hc
  have he' : (univ \ Z).image slot = R.image slot ∪ (Q.image slot \ B) := by
    have hdis : Disjoint (R.image slot) B := by
      apply disjoint_left.mpr
      intro s hs h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
      obtain ⟨w,hw,hh'⟩ := mem_image.mp (hb h)
      exact disjoint_left.mp hd hv (hin hh' ▸ hw)
    ext s
    constructor
    · intro hs
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hs
      have hne := (mem_sdiff.mp hw).2
      have hw' : w ∈ R ∪ Q := by rw [hp];exact mem_univ _
      rcases mem_union.mp hw' with h|h
      · exact mem_union_left _ (mem_image_of_mem _ h)
      exact mem_union_right _ (mem_sdiff.mpr
        ⟨mem_image_of_mem _ h,fun h' => hne (mem_filter.mpr ⟨h,h'⟩)⟩)
    intro hs
    rcases mem_union.mp hs with h|h
    · have hnot := disjoint_left.mp hdis h
      obtain ⟨w,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨w,mem_sdiff.mpr
        ⟨mem_univ _,fun hw => hnot (mem_filter.mp hw).2⟩,rfl⟩
    obtain ⟨hh',hne⟩ := mem_sdiff.mp h
    obtain ⟨w,_,rfl⟩ := mem_image.mp hh'
    exact mem_image.mpr ⟨w,mem_sdiff.mpr
      ⟨mem_univ _,fun hw => hne (mem_filter.mp hw).2⟩,rfl⟩
  have hdis : Disjoint (R.image slot) (Q.image slot \ B) := by
    apply disjoint_left.mpr
    intro s hs h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
    obtain ⟨w,hw,hh'⟩ := mem_image.mp (mem_sdiff.mp h).1
    exact disjoint_left.mp hd hv (hin hh' ▸ hw)
  rw [add_assoc,← bag_of_disjoint hdis,← he',bag,sum_image (fun _ _ _ _ h => hin h)]
  exact hu'

end RandomTree.Reserve
