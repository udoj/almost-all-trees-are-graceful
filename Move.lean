import Obstruction

noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G S : SimpleGraph (Fin n)} {z x y : Fin n}

def moved (G : SimpleGraph (Fin n)) (z x y : Fin n) : SimpleGraph (Fin n) :=
  fromEdgeSet (↑(insert s(z,y) (G.edgeFinset.erase s(x,y))) : Set (Sym2 (Fin n)))

structure Move (G S : SimpleGraph (Fin n)) (z x y : Fin n) : Prop where
  tree : S.IsTree
  edges : S.edgeFinset = insert s(z,y) (G.edgeFinset.erase s(x,y))
  gain : S.degree z = G.degree z + 1
  loss : S.degree x + 1 = G.degree x
  rest : ∀ i, i ≠ z → i ≠ x → S.degree i = G.degree i

theorem reattach (ht : G.IsTree) (R : Rooted G z) (hn : x ≠ z) (hy : y ≠ z)
    (hp : R.p y = x) : Move G (moved G z x y) z x y := by
  let S := moved G z x y
  have ha : G.Adj x y := by simpa [hp] using (R.step y hy).symm
  have hx := ha.ne
  have hz : ¬ G.Adj z y := fun h => hn (hp.symm.trans (R.first h))
  have he : S.edgeFinset = insert s(z,y) (G.edgeFinset.erase s(x,y)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      rw [mem_edgeFinset,mem_edgeSet]
      change (fromEdgeSet _).Adj i j ↔ _
      rw [fromEdgeSet_adj,mem_coe]
      refine and_iff_left_of_imp ?_
      intro h
      rcases mem_insert.mp h with h|h
      · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hy.symm
        exact hy
      exact (G.mem_edgeSet.mp (mem_edgeFinset.mp (mem_erase.mp h).2)).ne
  have adj (i j) : S.Adj i j ↔ (i=z ∧ j=y ∨ i=y ∧ j=z) ∨
      (¬(i=x ∧ j=y ∨ i=y ∧ j=x)) ∧ G.Adj i j := by
    rw [← S.mem_edgeSet,← mem_edgeFinset,he,mem_insert,mem_erase,ne_eq,
      Sym2.eq_iff,Sym2.eq_iff,mem_edgeFinset,mem_edgeSet]
  have hc : S.Connected := by
    refine (connected_iff_exists_forall_reachable S).mpr ⟨z,fun i => ?_⟩
    suffices ∀ m : ℕ, ∀ j, rank G z j = m → S.Reachable z j from this _ i rfl
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro j hj
      by_cases h : j = z
      · exact h.symm ▸ (Reachable.refl z : S.Reachable z z)
      by_cases h' : j = y
      · subst j
        exact ((adj z y).mpr (Or.inl (Or.inl ⟨rfl,rfl⟩))).reachable
      have hd := R.decrease j h
      have hs : S.Adj j (R.p j) := by
        refine (adj _ _).mpr (Or.inr ⟨?_,R.step j h⟩)
        rintro (⟨rfl,hp'⟩|⟨h',_⟩)
        · have hd' := R.decrease y hy
          rw [hp'] at hd
          rw [hp] at hd'
          omega
        contradiction
      exact (ih _ (hd.trans_eq hj) _ rfl).trans hs.symm.reachable
  have htree : S.IsTree := by
    have hh := ht.card_edgeFinset
    have h1 : s(x,y) ∈ G.edgeFinset := mem_edgeFinset.mpr (G.mem_edgeSet.mpr ha)
    have h2 : s(z,y) ∉ G.edgeFinset.erase s(x,y) :=
      fun h => hz (G.mem_edgeSet.mp (mem_edgeFinset.mp (mem_erase.mp h).2))
    refine isTree_iff_connected_and_card.mpr ⟨hc,?_⟩
    rw [Nat.card_eq_fintype_card,← edgeFinset_card,he,card_insert_of_not_mem h2,
      card_erase_add_one h1,Nat.card_eq_fintype_card]
    exact hh
  have hs (i j) : j ∈ S.neighborFinset i ↔ S.Adj i j := S.mem_neighborFinset i j
  refine ⟨htree,he,?_,?_,?_⟩
  · have h : S.neighborFinset z = insert y (G.neighborFinset z) := by
      ext i
      simp [hs,adj,hy.symm,hn.symm]
    rw [← card_neighborFinset_eq_degree,h,card_insert_of_not_mem (by simpa using hz)]
    rfl
  · have h : S.neighborFinset x = (G.neighborFinset x).erase y := by
      ext i
      simp [hs,adj,hn,hx]
    rw [← card_neighborFinset_eq_degree,h,card_erase_add_one ((G.mem_neighborFinset _ _).mpr ha)]
    rfl
  intro i hi hi'
  by_cases hu : i = y
  · subst i
    have h : S.neighborFinset y = insert z ((G.neighborFinset y).erase x) := by
      ext j
      simp [hs,adj,hy,hx.symm]
    have hh : z ∉ (G.neighborFinset y).erase x :=
      fun h => hz ((G.mem_neighborFinset y _).mp (mem_erase.mp h).2).symm
    rw [← card_neighborFinset_eq_degree,h,card_insert_of_not_mem hh,
      card_erase_add_one ((G.mem_neighborFinset _ _).mpr ha.symm)]
    rfl
  have h : S.neighborFinset i = G.neighborFinset i := by
    ext j
    simp [hs,adj,hi,hi',hu]
  exact congrArg card h

theorem Move.cost (h : Move G S z x y) (U : SimpleGraph (Fin n)) :
    (G.edgeFinset \ U.edgeFinset).card ≤ (S.edgeFinset \ U.edgeFinset).card + 1 := by
  refine (card_le_card ?_).trans (card_insert_le s(x,y) (S.edgeFinset \ U.edgeFinset))
  intro e he
  by_cases h' : e = s(x,y)
  · exact mem_insert.mpr (.inl h')
  obtain ⟨hu,hv⟩ := mem_sdiff.mp he
  rw [h.edges]
  exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨h',hu⟩),hv⟩)

end RandomTree.Prune
