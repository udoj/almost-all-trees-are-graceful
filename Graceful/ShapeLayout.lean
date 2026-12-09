import Graceful.ShapeOrder

noncomputable section
namespace RandomTree.Shapes
open Finset SimpleGraph Function Prune
open scoped Classical
variable {N k t L r b : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N}
    {W : Finset (Fin N)}

theorem make_layout (ht : G.IsTree) (hf : Fork G z) (hn : 8 ≤ N)
    (h : Region G z W L k) (hw : N-W.card ≤ b)
    (S : Sites G z k r b) (hp : S.parents ⊆ W)
    (hbr : b ≤ r) (hL : L ≤ t) :
    ∃ Λ : Layout G z k r b b N t, Control Λ := by
  obtain ⟨I⟩ := initial ht hf hn
  obtain ⟨D⟩ := S.cut
  obtain ⟨F,hF,hb⟩ := exists_subset_card_eq (hbr.trans S.pcount.ge)
  let E := zone G 3 (S.stars ∪ F)
  let A := (D.C ∩ W) \ E
  have ha : A ⊆ D.C := sdiff_subset.trans inter_subset_left
  have hu : A ⊆ W := sdiff_subset.trans inter_subset_right
  have hd : Disjoint A (Cut.excluded S F N) := by
    refine disjoint_left.mpr ?_
    intro v hv he
    obtain ⟨i,hi,hiv⟩ := in_zone.mp he
    rcases mem_insert.mp hi with rfl|hi
    · exact h.away v (hu hv) hiv
    rcases mem_union.mp hi with hi|hi
    · exact (mem_sdiff.mp hv).2 (in_zone.mpr ⟨i,hi,hiv⟩)
    have := G.degree_lt_card_verts i
    rw [Fintype.card_fin] at this
    exact (not_lt_of_ge this.le) (mem_filter.mp hi).2
  have he : A.card + (k+2)^3*(b+b) + b ≥ D.C.card := by
    have hsub : S.stars ∪ F ⊆ S.parents ∪ S.stars := by
      rw [union_comm];exact union_subset_union hF Subset.rfl
    have hE : E.card ≤ (k+2)^3*(b+b) :=
      (local_zone G k 3 _ (fun a ha' v hv =>
        S.separated.bounded a (hsub ha') v (hv.mono (by decide)))).trans
          (Nat.mul_le_mul_left _ ((card_union_le _ _).trans (by rw [hb,S.scount])))
    have h₁ : (D.C ∩ W).card ≤ A.card + E.card := card_le_card_sdiff_add_card
    have h₂ := card_sdiff_add_card_inter D.C W
    have h₃ : (D.C \ W).card ≤ b := by
      have ht' := card_le_card (sdiff_subset_sdiff (subset_univ D.C) (Subset.rfl : W ⊆ W))
      have h₄ := card_sdiff_add_card_eq_card (subset_univ W)
      rw [card_univ,Fintype.card_fin] at h₄
      omega
    omega
  have hsm : Small G A t := by
    intro v hv
    obtain ⟨B,hs,hv',ht',hc⟩ := h.small.mono hu v hv
    exact ⟨B,hs,hv',ht'.trans hL,hc⟩
  have hl : D.C.card-A.card ≤ Cut.budget G b F.card N t := by
    have hv : D.C.card ≤ N := by simpa using card_le_univ D.C
    have hl : N ≤ (N+2)^3 := (Nat.le_add_right ..).trans (Nat.le_self_pow (by decide) _)
    have hh : (N+2)^3 ≤ (N+2)^3*(b+F.card+1+2*Prune.mass G N) :=
      Nat.le_mul_of_pos_right _ (by omega)
    unfold Cut.budget
    exact (Nat.sub_le ..).trans (hv.trans (hl.trans (hh.trans (Nat.le_add_right ..))))
  obtain ⟨h₁,h₂⟩ := D.free_counts ht.1 hF ha hd
  have hr : r ≤ (A ∩ S.parents).card + F.card + N/(t+1) := by
    have hs : S.parents ⊆ (A ∩ S.parents) ∪ F := by
      intro i hi
      by_cases hi' : i ∈ F
      · exact mem_union_right _ hi'
      refine mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr
        ⟨D.parent_mem hi,hp hi⟩,?_⟩,hi⟩)
      intro hi''
      obtain ⟨j,hj,hji⟩ := in_zone.mp hi''
      apply Cut.retained F (le_refl k) i hi hi' hF
      exact in_zone.mpr ⟨j,mem_insert_of_mem (mem_union_left _ hj),hji⟩
    have := (card_le_card hs).trans (card_union_le _ _)
    rw [S.pcount] at this
    exact le_trans (by omega : r ≤ (A ∩ S.parents).card + F.card) (Nat.le_add_right ..)
  have ho : (internal G A).card + 2*r + 2*F.card ≤ N := by
    have := card_sdiff_add_card_inter A S.parents
    have := forest_edges ht A
    omega
  have hh := edge_cost G N ha
  have hj : (internal G D.C).card + 2*r = N-1 := D.inner_size ht
  have hm := Nat.mul_le_mul_right N hl
  let J : D.Forest F N t := ⟨A,ha,hd,hsm,hl,h₁,hr,h₂,ho,by omega⟩
  refine ⟨⟨I,S,D,F,hF,hb,J⟩,?_,?_⟩
  · change D.C.card - A.card ≤ 3*((k+2)^3*b)
    have hl' : b ≤ (k+2)^3*b := Nat.le_mul_of_pos_left _ (by positivity)
    rw [mul_add] at he
    omega
  intro v hv hv' hdeg
  change v ∉ A at hv'
  by_cases hm' : v ∈ W
  · have hvE : v ∈ E := Classical.byContradiction fun he' => hv' (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hv,hm'⟩,he'⟩)
    obtain ⟨i,hi,hiv⟩ := in_zone.mp hvE
    have hi' : i ∈ S.parents ∪ S.stars := (mem_union.mp hi).elim
      (fun hs => mem_union_right _ hs) (fun hs => mem_union_left _ (hF hs))
    exact (not_lt_of_ge (S.separated.bounded i hi' _ (hiv.mono (by decide))) hdeg).elim
  obtain ⟨a,had⟩ := h.boundary v hm' hdeg
  exact ⟨a,fun i hi => had i (hu hi)⟩

end RandomTree.Shapes
