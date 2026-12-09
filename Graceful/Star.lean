import Graceful.Pipeline

/-! Realizing a prescribed star of labels at a high-degree vertex. One
specified leaf of the star may be required to be a non-leaf of the tree. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function
open scoped Classical
variable {N : ℕ} {G : SimpleGraph (Fin N)} {v z w c u : Fin N} {T : Finset (Fin N)}

theorem far_neighbor (ht : G.Connected) (hz : ¬ Near G 12 z v) :
    ∃ w, G.Adj v w ∧ 2 ≤ G.degree w := by
  by_contra! hh
  have h : ∀ i, i = v ∨ G.Adj v i := by
    refine propagate ht (P:=fun i => i = v ∨ G.Adj v i) v (Or.inl rfl) ?_
    intro i j ha hi
    rcases hi with rfl|hi
    · exact Or.inr ha
    have hp := (G.degree_pos_iff_exists_adj i).mpr ⟨v,hi.symm⟩
    have h₁ := hh _ hi
    exact Or.inl (leaf_unique (by omega : G.degree i = 1) ha hi.symm)
  rcases h z with h|h
  · exact hz (h ▸ Near.refl _)
  exact hz ((Near.refl _).append h.symm)

theorem named_embedding {U : Finset (Fin N)} (hs : T.card ≤ U.card)
    (hw : w ∈ U) (u : Fin N) :
    ∃ a : Fin N → Fin N, Set.InjOn a ↑T ∧ (∀ i ∈ T, a i ∈ U) ∧ (u ∈ T → a u = w) := by
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α:=↥T) (β:=↥U) (by simpa)
  let b : Fin N → ↥U := fun i => if h : i ∈ T then e ⟨i,h⟩ else ⟨w,hw⟩
  let p := Equiv.swap (b u) (⟨w,hw⟩ : ↥U)
  refine ⟨fun i => (p (b i)).val,?_,fun _ _ => Subtype.property _,fun _ => by simp [p]⟩
  intro i hi j hj he
  have h : b i = b j := p.injective (Subtype.ext he)
  rw [show b i = e ⟨i,hi⟩ from dif_pos hi,show b j = e ⟨j,hj⟩ from dif_pos hj] at h
  exact congrArg Subtype.val (e.injective h)

structure StarAt (G : SimpleGraph (Fin N)) (v c u : Fin N) (T : Finset (Fin N)) where
  X : Piece G
  near : ∀ i ∈ X.A, Near G 1 v i
  center : v ∈ X.A
  label : X.f v = c
  pos : X.pos = insert c T
  dif : X.dif = T.image (distLabel c)
  branch : u ∈ T → ∃ w ∈ X.A, G.Adj v w ∧ 2 ≤ G.degree w ∧ X.f w = u

theorem star_at (ht : G.IsTree) (hz : ¬ Near G 12 z v)
    (hcard : T.card ≤ G.degree v) (hc : c ∉ T) (hd : Set.InjOn (distLabel c) ↑T) (u : Fin N) :
    Nonempty (StarAt G v c u T) := by
  haveI : Nonempty (Fin N) := ⟨v⟩
  obtain ⟨w,hw,hw'⟩ := far_neighbor ht.1 hz
  obtain ⟨a,ha,hg,he⟩ := named_embedding (U:=G.neighborFinset v) hcard
    ((G.mem_neighborFinset _ _).mpr hw) u
  let P := insert c T
  let g := update a c v
  have h0 : g c = v := update_self _ _ _
  have h₁ (i) (hi : i ∈ T) : g i = a i :=
    update_of_ne (show i ≠ c from fun h => hc (h ▸ hi)) _ _
  have h₂ (i) (hi : i ∈ T) : G.Adj v (g i) := by
    rw [h₁ i hi];exact (G.mem_neighborFinset _ _).mp (hg _ hi)
  have hinj : Set.InjOn g ↑P := by
    rw [show P = insert c T from rfl,coe_insert,Set.injOn_insert (show c ∉ (↑T : Set _) from hc)]
    refine ⟨ha.congr (fun i hi => (h₁ i hi).symm),?_⟩
    rintro ⟨i,hi,hee⟩
    exact (h₂ i hi).ne (h0.symm.trans hee.symm)
  let A := P.image g
  let f := Function.invFunOn g (↑P : Set _)
  have hf (i) (hi : i ∈ P) : f (g i) = i := hinj.leftInvOn_invFunOn hi
  have hpos : A.image f = P := by
    unfold A
    rw [image_image]
    exact (image_congr (g:=id) (fun i hi => hf i hi)).trans image_id
  have hac : A.card = P.card := card_image_of_injOn hinj
  have hvalid : Set.InjOn f ↑A := card_image_iff.mp (by rw [hpos,hac])
  have hv : v ∈ A := mem_image.mpr ⟨c,mem_insert_self _ _,h0⟩
  have hfv : f v = c := h0 ▸ hf c (mem_insert_self _ _)
  have hn : ∀ i ∈ A, Near G 1 v i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rcases mem_insert.mp hj with rfl|hj
    · rw [h0];exact Near.refl _
    exact (Near.refl _).append (h₂ j hj)
  have hs : T.image (distLabel c) ⊆ lengths G A f := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hip : i ∈ P := mem_insert_of_mem hi
    exact in_lengths hv (mem_image_of_mem g hip) (h₂ _ hi) (by rw [hfv,hf i hip])
  have hh := forest_edges ht A
  rw [hac,show P = insert c T from rfl,card_insert_of_not_mem hc,Nat.add_sub_cancel] at hh
  have hsize : (lengths G A f).card ≤ T.card := card_image_le.trans hh
  have hdif := eq_of_subset_of_card_le hs (hsize.trans (card_image_of_injOn hd).ge)
  have hh' : Set.InjOn (partialLength f) ↑(internal G A) := by
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    change _ ≤ (lengths G A f).card
    rwa [← hdif,card_image_of_injOn hd]
  refine ⟨⟨⟨A,f,hvalid,hh'⟩,hn,hv,hfv,hpos,hdif.symm,?_⟩⟩
  intro hu
  have hu' : u ∈ P := mem_insert_of_mem hu
  have huw : g u = w := (h₁ u hu).trans (he hu)
  exact ⟨w,mem_image.mpr ⟨u,hu',huw⟩,hw,hw',by change f w = u; rw [← huw,hf u hu']⟩

end RandomTree.Prune
