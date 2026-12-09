import Graceful.ShapeOrder

/-! A separator for any induced subforest. Choose a deepest vertex
with more than L descendants still under consideration. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {z : Fin n}

theorem Rooted.separator (R : Rooted G z) (L : ℕ) (A : Finset (Fin n)) :
    ∃ W ⊆ A, Small G W L ∧ (A.card - W.card) * (L+1) ≤ A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hs : A.card ≤ L
    · exact ⟨A,Subset.rfl,fun v hv => ⟨A,Subset.rfl,hv,hs,fun _ _ _ h _ => h⟩,by simp⟩
    let D := univ.filter fun v => L < (R.branch A v).card
    have hz : z ∈ D := by
      have he : R.branch A z = A := filter_true_of_mem fun i _ => Rooted.Below.all R i
      exact mem_filter.mpr ⟨mem_univ _,by rw [he];omega⟩
    obtain ⟨v,hv,hm⟩ := exists_max_image D (rank G z) ⟨z,hz⟩
    let B := R.branch A v
    have hB : L < B.card := (mem_filter.mp hv).2
    have hA : B ⊆ A := filter_subset _ _
    have hsize := card_sdiff_add_card_eq_card hA
    obtain ⟨U,hU,hsm,hc⟩ := ih (A \ B)
      ⟨sdiff_subset,fun h => not_le_of_gt (show (A \ B).card < A.card by omega) (card_le_card h)⟩
    let W := U ∪ B.erase v
    have hw : W ⊆ A := union_subset (hU.trans sdiff_subset) ((erase_subset ..).trans hA)
    have hv' : v ∉ W := by
      intro h
      rcases mem_union.mp h with h|h
      · obtain ⟨ha,hb⟩ := mem_sdiff.mp (hU h)
        exact hb (mem_filter.mpr ⟨ha,.here⟩)
      exact (mem_erase.mp h).1 rfl
    have hsep (i) (hi : i ∈ B.erase v) (j) (hj : j ∈ U) (he : G.Adj i j) : False := by
      have hi' := (mem_filter.mp (mem_erase.mp hi).2).2
      obtain ⟨ha,hb⟩ := mem_sdiff.mp (hU hj)
      exact (mem_erase.mp hi).1 (hi'.boundary he (fun h => hb (mem_filter.mpr ⟨ha,h⟩))).1
    refine ⟨W,hw,?_,?_⟩
    · intro i hi
      rcases mem_union.mp hi with hi|hi
      · obtain ⟨C,hC,hai,hci,hcl⟩ := hsm i hi
        refine ⟨C,hC.trans subset_union_left,hai,hci,?_⟩
        intro j hj k hk he
        rcases mem_union.mp hk with hk|hk
        · exact hcl _ hj _ hk he
        exact (hsep _ hk _ (hC hj) he.symm).elim
      obtain ⟨hn,ha⟩ := mem_erase.mp hi
      obtain ⟨u,hu,hp,hb⟩ := (mem_filter.mp ha).2.child.resolve_left hn
      have ht : (R.branch A u).card ≤ L := by
        apply le_of_not_gt; intro h
        have hd := R.decrease u hu
        rw [hp] at hd
        exact (not_le_of_gt hd) (hm _ (mem_filter.mpr ⟨mem_univ _,h⟩))
      refine ⟨W ∩ R.branch A u,inter_subset_left,
        mem_inter.mpr ⟨mem_union_right _ hi,mem_filter.mpr ⟨(mem_filter.mp ha).1,hb⟩⟩,
        (card_le_card inter_subset_right).trans ht,?_⟩
      intro j hj k hk he
      refine mem_inter.mpr ⟨hk,mem_filter.mpr ⟨hw hk,?_⟩⟩
      apply Classical.byContradiction;intro h
      have hh := ((mem_filter.mp (mem_inter.mp hj).2).2.boundary he h).2
      exact hv' (hh.trans hp ▸ hk)
    · have hd : Disjoint U (B.erase v) := disjoint_left.mpr fun i hi hi' =>
        (mem_sdiff.mp (hU hi)).2 (mem_erase.mp hi').2
      have he : B.card ≤ (B.erase v).card + 1 := by
        by_cases h : v ∈ B
        · exact (card_erase_add_one h).symm.le
        simp [erase_eq_of_not_mem h]
      have hg : A.card - W.card ≤ ((A \ B).card - U.card) + 1 := by
        unfold W
        rw [card_union_of_disjoint hd]
        omega
      exact (Nat.mul_le_mul_right _ hg).trans (by rw [add_mul,one_mul];omega)

end RandomTree.Prune
