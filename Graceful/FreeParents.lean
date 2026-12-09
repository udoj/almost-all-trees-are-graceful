import Graceful.FirstFour

noncomputable section
namespace RandomTree.Prune.Cut
open Finset SimpleGraph Function
open scoped Classical
variable {N k r s : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N}
    {S : Sites G z k r s} (D : Cut S)

theorem parent_nearby {i v} (hi : i ∈ S.parents) (h : Near G 1 i v) (hne : v ≠ D.x i) :
    v ∈ D.C := by
  refine mem_sdiff.mpr ⟨mem_univ _,fun hv => ?_⟩
  rcases mem_union.mp hv with hm|hm
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    have he := common_root (S:=S) hi hj h.incr (D.path_dist hj).1
    exact hne (congrArg D.x he.symm)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  have he := common_root (S:=S) hi hj h.incr (D.path_dist hj).2
  subst j
  rw [Near] at h
  rcases h with h|⟨w,hw,ha⟩
  · exact D.ne i hi h
  change i = w at hw
  subst w
  exact (D.first i hi).ne (leaf_unique (D.leaf i hi) ha.symm (D.last i hi).symm)

theorem extra (ht : G.Connected) {i} (hi : i ∈ S.parents) :
    ∃ v ∈ D.C, G.Adj i v ∧ v ∉ S.parents := by
  suffices ∃ v, G.Adj i v ∧ v ≠ D.x i by
    obtain ⟨v,hv,hn⟩ := this
    have hh : Near G 1 i v := (Near.refl _).append hv
    exact ⟨v,D.parent_nearby hi hh hn,hv,fun h =>
      hv.ne (common_root (S:=S) hi h hh.incr (Near.refl _))⟩
  by_contra! h
  have he : ∀ v, v = i ∨ v = D.x i ∨ v = D.y i := by
    refine propagate ht (P:=fun v => v = i ∨ v = D.x i ∨ v = D.y i) i (Or.inl rfl) ?_
    intro u v ha hu
    rcases hu with rfl|rfl|rfl
    · exact Or.inr (Or.inl (h _ ha))
    · rcases two_neighbors (D.middle i hi) (D.first i hi).symm (D.last i hi) (D.ne i hi) ha with h'|h'
      · exact Or.inl h'
      exact Or.inr (Or.inr h')
    exact Or.inr (Or.inl (leaf_unique (D.leaf i hi) ha (D.last i hi).symm))
  have ha := S.separated.away _ (mem_union_left _ hi)
  rcases he z with hh|hh|hh <;> rw [hh] at ha
  · exact ha (Near.refl _)
  · exact ha ((D.path_dist hi).1.symm.mono (by decide))
  exact ha ((D.path_dist hi).2.symm.mono (by decide))

theorem distinct_extra (ht : G.Connected) {F : Finset (Fin N)} (hf : F ⊆ S.parents) :
    ∃ E ⊆ D.C \ S.parents, E.card = F.card ∧ ∀ v ∈ E, ∃ i ∈ F, G.Adj i v := by
  haveI : Nonempty (Fin N) := ⟨z⟩
  choose! g hg ha hn using fun i hi => D.extra ht (hf (a:=i) hi)
  refine ⟨F.image g,?_,card_image_of_injOn ?_,?_⟩
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_sdiff.mpr ⟨hg i hi,hn i hi⟩
  · intro i hi j hj he
    refine common_root (S:=S) (hf hi) (hf hj) ((Near.refl _).append (ha i hi)) ?_
    rw [he]
    exact (Near.refl _).append (ha j hj)
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  exact ⟨i,hi,ha i hi⟩

end RandomTree.Prune.Cut
