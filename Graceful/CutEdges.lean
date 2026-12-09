import Graceful.Cut

noncomputable section
namespace RandomTree.Prune.Cut
open Finset SimpleGraph Function
open scoped Classical
variable {N k r s : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N}
    {S : Sites G z k r s} (D : Cut S)

def inner := G.edgeFinset ∩ D.C.sym2
def spokes := S.parents.image fun i => s(i,D.x i)
def tips := S.parents.image fun i => s(D.x i,D.y i)

theorem out_x {i} (hi : i ∈ S.parents) : D.x i ∉ D.C :=
  fun h => (mem_sdiff.mp h).2 (mem_union_left _ (mem_image_of_mem D.x hi))

theorem out_y {i} (hi : i ∈ S.parents) : D.y i ∉ D.C :=
  fun h => (mem_sdiff.mp h).2 (mem_union_right _ (mem_image_of_mem D.y hi))

theorem spoke_size : D.spokes.card = r := by
  rw [spokes,card_image_of_injOn,S.pcount]
  intro i hi j hj he
  rcases Sym2.eq_iff.mp he with h|h
  · exact h.1
  exact (D.out_x hj (h.1 ▸ D.parent_mem hi)).elim

theorem tip_size : D.tips.card = r := by
  rw [tips,card_image_of_injOn,S.pcount]
  intro i hi j hj he
  rcases Sym2.eq_iff.mp he with h|h
  · exact D.x_inj hi hj h.1
  have hh := D.middle i hi
  rw [h.1,D.leaf j hj] at hh
  omega

theorem outer_apart : Disjoint D.spokes D.tips := by
  refine disjoint_left.mpr ?_
  intro e he hf
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  obtain ⟨j,hj,h⟩ := mem_image.mp hf
  rcases Sym2.eq_iff.mp h with hh|hh
  · exact D.out_x hj (hh.1.symm ▸ D.parent_mem hi)
  exact D.out_y hj (hh.2.symm ▸ D.parent_mem hi)

theorem inner_apart : Disjoint D.inner (D.spokes ∪ D.tips) := by
  refine disjoint_left.mpr ?_
  intro e he hf
  have hc := (mem_inter.mp he).2
  rcases mem_union.mp hf with hh|hh <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
  · exact D.out_x hi (mk_mem_sym2_iff.mp hc).2
  exact D.out_x hi (mk_mem_sym2_iff.mp hc).1

theorem at_removed {a b : Fin N} (ha : a ∉ D.C) (hab : G.Adj a b) :
    s(a,b) ∈ D.spokes ∪ D.tips := by
  have ht : a ∈ D.removed := by simpa [C] using ha
  rcases mem_union.mp ht with hx|hy
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rcases two_neighbors (D.middle i hi) (D.first i hi).symm (D.last i hi) (D.ne i hi) hab with h|h
    · subst b
      exact mem_union_left _ (mem_image.mpr ⟨i,hi,Sym2.eq_swap⟩)
    subst b
    exact mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  rw [leaf_unique (D.leaf i hi) hab (D.last i hi).symm]
  exact mem_union_right _ (mem_image.mpr ⟨i,hi,Sym2.eq_swap⟩)

theorem partition : G.edgeFinset = D.inner ∪ (D.spokes ∪ D.tips) := by
  ext e
  constructor
  · intro he
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
      by_cases ha : a ∈ D.C
      · by_cases hb : b ∈ D.C
        · exact mem_union_left _ (mem_inter.mpr ⟨he,mk_mem_sym2_iff.mpr ⟨ha,hb⟩⟩)
        rw [Sym2.eq_swap]
        exact mem_union_right _ (D.at_removed hb hab.symm)
      exact mem_union_right _ (D.at_removed ha hab)
  intro he
  rcases mem_union.mp he with h|h
  · exact (mem_inter.mp h).1
  rcases mem_union.mp h with h|h <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  · exact mem_edgeFinset.mpr (G.mem_edgeSet.mpr (D.first i hi))
  exact mem_edgeFinset.mpr (G.mem_edgeSet.mpr (D.last i hi))

theorem inner_size (ht : G.IsTree) : D.inner.card + 2*r = N-1 := by
  have h := ht.card_edgeFinset
  rw [D.partition,card_union_of_disjoint D.inner_apart,card_union_of_disjoint D.outer_apart,
    D.spoke_size,D.tip_size,Fintype.card_fin] at h
  omega

theorem balance (ht : G.IsTree) {f : Fin N → Fin N} (hz : (f z).val = 0)
    (hf : Set.InjOn f D.C) (he : Set.InjOn (partialLength f) D.inner) :
    (D.core f hz).P.card = 2*r ∧ (D.core f hz).D.card = 2*r := by
  let L := D.core f hz
  have hr : L.I.card = r := S.pcount
  have ha : L.A.card = r := by
    change (L.I.image f).card = r
    rw [card_image_of_injOn (hf.mono L.inside),hr]
  have hs : L.E.image (partialLength L.f) ⊆ Icc 1 (N-1) := by
    intro d hd
    obtain ⟨e,he',rfl⟩ := mem_image.mp hd
    induction e using Sym2.inductionOn with
    | _ a b =>
      have had := G.mem_edgeSet.mp (mem_edgeFinset.mp (mem_inter.mp he').1)
      obtain ⟨ha',hb'⟩ := mk_mem_sym2_iff.mp (mem_inter.mp he').2
      have hn : f a ≠ f b := fun eq => had.ne (hf ha' hb' eq)
      rw [mem_Icc]
      change 1 ≤ distLabel (f a) (f b) ∧ distLabel (f a) (f b) ≤ N-1
      unfold distLabel;omega
  have h := L.balanced hf he hs (by rw [hr];exact D.size) (by rw [hr];exact D.inner_size ht)
  rw [ha] at h
  exact h

end RandomTree.Prune.Cut
