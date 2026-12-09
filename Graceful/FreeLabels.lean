import Graceful.FirstMatching

/-! Assign as many unused parent-coloured labels as possible to the free
parents. No edge acquires a difference at this stage. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function Placement Colour
open scoped Classical
variable {N K k r s b t d : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N}
    {y : Draw N → Hue} {L : Layout G z k r s b K t}

def parentsOnly (y : Draw N → Hue) := univ.filter fun x => y (false,x) = 0

def Layout.active (L : Layout G z k r s b K t) :=
  L.first.A ∪ L.forest.A ∪ zone G 2 L.sites.stars

theorem Layout.isolated (L : Layout G z k r s b K t)
    (i) (hi : i ∈ L.free) (v) (hv : v ∈ L.active) : ¬ Near G 1 i v := by
  intro h
  have ha := mem_union_left L.sites.stars (L.subset hi)
  rcases mem_union.mp hv with hh|hh
  · rcases mem_union.mp hh with hh|hh
    · exact L.sites.separated.away _ ha (((L.first.near v hh).trans h.symm).mono (by decide))
    exact L.free_far v hh i hi (h.mono (by decide))
  obtain ⟨j,hj,hv'⟩ := in_zone.mp hh
  have he := L.sites.separated.apart _ ha j (mem_union_right _ hj)
    ((h.trans hv'.symm).mono (by decide))
  exact disjoint_left.mp L.sites.apart (L.subset hi) (he.symm ▸ hj)

theorem Layout.isolated_piece (L : Layout G z k r s b K t)
    {I P : Finset (Fin N)} (hi : I ⊆ L.free) (hc : I.card = P.card) :
    ∃ Y : Piece G, Y.A = I ∧ Y.pos = P ∧ Y.dif = ∅ := by
  have hm : internal G I = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro e he
    induction e using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨h₁,h₂⟩ := mem_inter.mp he
      obtain ⟨hu,hv⟩ := mk_mem_sym2_iff.mp h₂
      have ha := G.mem_edgeSet.mp (mem_edgeFinset.mp h₁)
      exact ha.ne (L.sites.separated.apart i (mem_union_left _ (L.subset (hi hu)))
        j (mem_union_left _ (L.subset (hi hv))) ((Near.refl _).append ha))
  let u := equivOfCardEq hc
  let f : Fin N → Fin N := fun v => if h : v ∈ I then (u ⟨v,h⟩).val else z
  have he (i) (h : i ∈ I) : f i = (u ⟨i,h⟩).val := dif_pos h
  have hp : I.image f = P := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      rw [he j hj]
      exact Subtype.property _
    intro h
    obtain ⟨⟨j,hj⟩,hu⟩ := u.surjective ⟨i,h⟩
    exact mem_image.mpr ⟨j,hj,(he j hj).trans (congrArg Subtype.val hu)⟩
  have ho : Valid G I f := by
    refine ⟨card_image_iff.mp (hp ▸ hc.symm),?_⟩
    rw [hm,coe_empty];exact Set.injOn_empty _
  exact ⟨⟨I,f,ho⟩,rfl,hp,show lengths G I f = ∅ by simp [lengths,hm]⟩

structure Assigned (M : Matched L d y) where
  next : Matched L d y
  contains : M.A ⊆ next.A
  same : Set.EqOn next.f M.f ↑M.A
  only : next.A ⊆ M.A ∪ L.free
  dif : lengths G next.A next.f = lengths G M.A M.f
  colours : next.A.image next.f ⊆ M.A.image M.f ∪ parentsOnly y
  unused : (parentsOnly y \ next.A.image next.f).card =
    (parentsOnly y \ M.A.image M.f).card - b

theorem assign (M : Matched L d y) (hm : M.A ⊆ L.active) : Nonempty (Assigned M) := by
  let H := parentsOnly y \ M.A.image M.f
  let n := min b H.card
  obtain ⟨I,hI,hi⟩ := exists_subset_card_eq (show n ≤ L.free.card from (min_le_left _ _).trans L.count.ge)
  obtain ⟨P,hP,hp⟩ := exists_subset_card_eq (show n ≤ H.card from min_le_right _ _)
  obtain ⟨Y,hY,hy,he⟩ := L.isolated_piece hI (hi.trans hp.symm)
  let X : Piece G := ⟨M.A,M.f,M.valid⟩
  have hs : X.Apart Y := by
    refine ⟨disjoint_left.mpr ?_,?_,?_,by simp [he]⟩
    · intro i hx hu
      exact L.isolated i (hI (hY ▸ hu)) i (hm hx) (Near.refl _)
    · intro i hx j hu ha
      exact L.isolated j (hI (hY ▸ hu)) i (hm hx) ((Near.refl _).append ha.symm)
    rw [hy]
    exact disjoint_right.mpr fun _ h => (mem_sdiff.mp (hP h)).2
  obtain ⟨Z,hZ⟩ := hs.join
  have hv : Z.A = M.A ∪ I := by rw [hZ.vertices,hY]
  have hl : M.A ⊆ Z.A := by rw [hv];exact subset_union_left
  have hu : Z.A ⊆ M.A ∪ L.free := by rw [hv];exact union_subset_union Subset.rfl hI
  have hd : Z.dif = X.dif := by rw [hZ.differences,he,union_empty]
  have hz : Z.pos = M.A.image M.f ∪ P := by rw [hZ.positions,hy];rfl
  have h₁ : Z.A ⊆ L.cut.C := hu.trans (union_subset M.inside (L.subset.trans L.cut.parent_mem))
  have h₂ : Z.A ⊆ L.region := by
    apply hu.trans
    refine union_subset M.wherePlaced ?_
    intro i hh
    exact mem_union_right _ (in_zone.mpr ⟨i,mem_union_left _ (L.subset hh),Near.refl _⟩)
  have h₃ : Disjoint (openPos y) Z.pos := by
    rw [hz,disjoint_union_right]
    refine ⟨M.positions,disjoint_left.mpr ?_⟩
    intro i hx hy'
    have h₄ := (mem_filter.mp hx).2
    have h₅ := (mem_filter.mp (mem_sdiff.mp (hP hy')).1).2
    exact (by decide : (1:Hue) ≠ 0) (h₄.symm.trans h₅)
  have h₄ : Disjoint (openDiff y) Z.dif := hd.symm ▸ M.differences
  have h₅ := (Nat.sub_le_sub_left (card_le_card hl) L.forest.A.card).trans M.missed
  let Q : Matched L d y := ⟨Z.A,Z.f,Z.valid,h₁,M.start.trans hl,
    fun _ h => (hZ.left (M.start h)).trans (M.agrees h),h₂,h₅,h₃,h₄⟩
  refine ⟨⟨Q,hl,hZ.left,hu,hd,?_,?_⟩⟩
  · change Z.pos ⊆ _
    rw [hz]
    exact union_subset_union Subset.rfl (hP.trans sdiff_subset)
  change (parentsOnly y \ Z.pos).card = H.card - b
  rw [hz,show parentsOnly y \ (M.A.image M.f ∪ P) = H \ P by
    ext i;simp [H];tauto,card_sdiff hP,hp]
  unfold n
  omega

end RandomTree.Prune
