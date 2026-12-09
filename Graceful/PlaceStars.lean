import Graceful.StarList

noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function
open scoped Classical
variable {N k r s : ℕ} {G : SimpleGraph (Fin N)} {z v c : Fin N} {E : Type} [Fintype E]

def Start.piece (H : Start G z) : Piece G := ⟨H.A,H.f,H.ok⟩

theorem far_apart {X Y : Piece G} {a b : Fin N} (ha : ∀ i ∈ X.A, Near G 2 a i)
    (hb : ∀ j ∈ Y.A, Near G 2 b j) (h : ¬Near G 12 a b)
    (hp : Disjoint X.pos Y.pos) (hd : Disjoint X.dif Y.dif) : X.Apart Y := by
  refine ⟨disjoint_left.mpr ?_,?_,hp,hd⟩
  · intro i hi hj
    exact h (((ha _ hi).trans (hb _ hj).symm).mono (by decide))
  intro i hi j hj he
  exact h ((((ha i hi).append he).trans (hb j hj).symm).mono (by decide))

namespace StarList
variable (P : StarList N E)

theorem at_site (ht : G.IsTree) (hz : ¬ Near G 12 z v) (hd : 8 ≤ G.degree v) (hc : c ∈ P.bases) :
    ∃ X : Piece G, (∀ i ∈ X.A, Near G 2 v i) ∧ X.pos = P.labels c ∧ X.dif = P.lens c := by
  have hh : (P.leaves c).card ≤ G.degree v := card_image_le.trans ((P.cap c).trans hd)
  obtain ⟨S⟩ := star_at ht hz hh (P.not_leaf hc) (P.gap_inj c) (P.T P.a)
  by_cases h : c = P.C P.a
  · have hu : P.T P.a ∈ P.leaves c := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h.symm⟩)
    have he : P.T P.b ∉ S.X.pos := by
      rw [S.pos]
      intro hm
      rcases mem_insert.mp hm with hm|hm
      · exact P.no_joint hc hm
      obtain ⟨i,hi,he'⟩ := mem_image.mp hm
      have hei := P.tips he'
      exact P.no_joint hc (P.joint.trans (hei ▸ (mem_filter.mp hi).2))
    have hg : distLabel (P.T P.a) (P.T P.b) ∉ S.X.dif := by
      rw [S.dif,P.joint]
      intro hm
      obtain ⟨a,ha,ha'⟩ := mem_image.mp hm
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      have hci := (mem_filter.mp hi).2
      have he' : i = P.b := P.gaps (by simp only [hci,ha'])
      exact P.no_joint hc (P.joint.trans (he' ▸ hci))
    obtain ⟨Y,hn,hp,hg'⟩ := S.extend ht hu _ he hg
    exact ⟨Y,hn,by rw [hp,S.pos,labels,if_pos h],
      by rw [hg',S.dif,P.joint,lens,if_pos h,gap]⟩
  exact ⟨S.X,fun i hi => (S.near i hi).incr,by rw [labels,if_neg h,S.pos],
    by rw [lens,if_neg h,S.dif]⟩

theorem install (ht : G.IsTree) (H : Start G z) {Q : Finset (Fin N)}
    (hq : Separated G z k Q) (hd : ∀ v ∈ Q, 8 ≤ G.degree v) (hn : P.bases.card ≤ Q.card)
    (hp : ∀ c ∈ P.bases, Disjoint H.piece.pos (P.labels c))
    (hg : ∀ c ∈ P.bases, Disjoint H.piece.dif (P.lens c)) :
    ∃ X : Piece G, H.A ⊆ X.A ∧ X.A ⊆ H.A ∪ zone G 2 Q ∧ Set.EqOn X.f H.f ↑H.A ∧
      X.pos = H.piece.pos ∪ P.bases.biUnion P.labels ∧
      X.dif = H.piece.dif ∪ P.bases.biUnion P.lens := by
  haveI : Nonempty (Piece G) := ⟨H.piece⟩
  obtain ⟨i,hi⟩ := card_pos.mp ((card_pos.mpr ⟨_,P.owner_mem P.a⟩).trans_le hn)
  obtain ⟨a,ha,ha',_⟩ := named_embedding hn hi z
  choose! Y hY he hu using fun c hc => P.at_site ht (hq.away _ (ha' c hc)) (hd _ (ha' c hc)) hc
  have hh (c) (hc : c ∈ P.bases) : H.piece.Apart (Y c) := by
    apply far_apart (X:=H.piece) H.near (hY c hc) (hq.away _ (ha' c hc))
    · rw [he c hc];exact hp c hc
    rw [hu c hc];exact hg c hc
  have hj (c) (hc : c ∈ P.bases) (d) (hd' : d ∈ P.bases) (h : c ≠ d) :
      (Y c).Apart (Y d) := by
    apply far_apart (hY c hc) (hY d hd')
      (fun hv => h (ha hc hd' (hq.apart _ (ha' c hc) _ (ha' d hd') hv)))
    · rw [he c hc,he d hd'];exact P.label_apart hc hd' h
    rw [hu c hc,hu d hd'];exact P.lens_apart hc hd' h
  obtain ⟨X,hX⟩ := Piece.glue hh hj
  refine ⟨X,by rw [hX.vertices];exact subset_union_left,?_,hX.left,?_,?_⟩
  · rw [hX.vertices]
    refine union_subset_union Subset.rfl (biUnion_subset.mpr ?_)
    intro c hc j hj'
    exact in_zone.mpr ⟨a c,ha' c hc,hY c hc j hj'⟩
  · rw [hX.positions]
    exact congrArg (H.piece.pos ∪ ·) (biUnion_congr rfl he)
  rw [hX.differences]
  exact congrArg (H.piece.dif ∪ ·) (biUnion_congr rfl hu)

end StarList
end RandomTree.Prune
