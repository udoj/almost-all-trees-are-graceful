import Graceful.OpenBands

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}

variable {G : SimpleGraph (V m)} {A : Finset (V m)}

structure Parts (G : SimpleGraph (V m)) (A : Finset (V m)) (t : ℕ) where
  ids : Finset (V m)
  part : V m → Finset (V m)
  self : ∀ v ∈ ids, v ∈ part v
  size : ∀ v ∈ ids, (part v).card ≤ t
  sub : ∀ v ∈ ids, part v ⊆ A
  cover : ∀ v ∈ A, ∃ i ∈ ids, v ∈ part i
  sep : ∀ i ∈ ids, ∀ l ∈ ids, i ≠ l → ∀ v ∈ part i, ∀ u ∈ part l, v ≠ u ∧ ¬G.Adj v u

theorem partition_exists (hs : Small G A t) : Nonempty (Parts G A t) := by
  induction A using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|⟨v,hv⟩
    · subst S; exact ⟨⟨∅,fun _ => ∅,by simp,by simp,by simp,by simp,by simp⟩⟩
    obtain ⟨Y,hy,hh,hc,hz⟩ := hs v hv
    have he : S \ Y ⊂ S := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hv)).2 hh⟩
    obtain ⟨Q⟩ := ih (S \ Y) he (Small.mono hs sdiff_subset)
    have notin (i) (hi : i ∈ Q.ids) : i ≠ v :=
      fun he' => (mem_sdiff.mp (Q.sub _ hi (Q.self _ hi))).2 (he' ▸ hh)
    let P := update Q.part v Y
    have self : P v = Y := update_self _ _ _
    have old (i) (hi : i ∈ Q.ids) : P i = Q.part i := update_of_ne (notin _ hi) _ _
    have apart (u) (hu : u ∈ Y) (i) (hi : i ∈ Q.ids) (w) (hw : w ∈ Q.part i) :
        u ≠ w ∧ ¬G.Adj u w := by
      obtain ⟨hs',hn⟩ := mem_sdiff.mp (Q.sub _ hi hw)
      exact ⟨fun he' => hn (he' ▸ hu),fun ha => hn (hz _ hu _ hs' ha)⟩
    refine ⟨⟨insert v Q.ids,P,?_,?_,?_,?_,?_⟩⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · rwa [self]
      rw [old i hi];exact Q.self _ hi
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · rwa [self]
      rw [old i hi];exact Q.size _ hi
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · rwa [self]
      rw [old i hi];exact (Q.sub _ hi).trans sdiff_subset
    · intro u hu
      by_cases ha : u ∈ Y
      · exact ⟨v,mem_insert_self _ _,self.symm ▸ ha⟩
      obtain ⟨i,hi,hu'⟩ := Q.cover _ (mem_sdiff.mpr ⟨hu,ha⟩)
      exact ⟨i,mem_insert_of_mem hi,(old i hi).symm ▸ hu'⟩
    intro i hi l hl hn u hu w hw
    rcases mem_insert.mp hi with rfl|hi₁ <;> rcases mem_insert.mp hl with rfl|hl
    · exact (hn rfl).elim
    · rw [self] at hu;rw [old l hl] at hw;exact apart _ hu _ hl _ hw
    · rw [self] at hw;rw [old i hi₁] at hu
      obtain ⟨h₁,h₂⟩ := apart _ hw _ hi₁ _ hu
      exact ⟨Ne.symm h₁,fun he => h₂ he.symm⟩
    rw [old i hi₁] at hu;rw [old l hl] at hw
    exact Q.sep _ hi₁ _ hl hn _ hu _ hw

namespace Parts
variable (U : Parts G A t)
abbrev block (i : ↥U.ids) := U.part i.val

theorem uniq {i l : ↥U.ids} {v : V m} (hi : v ∈ U.block i) (hl : v ∈ U.block l) : i = l :=
  Subtype.ext (by by_contra h;exact (U.sep _ i.property _ l.property h _ hi _ hl).1 rfl)

theorem closed {i : ↥U.ids} {v w : V m} (hi : v ∈ U.block i) (hw : w ∈ A) (h : G.Adj v w) :
    w ∈ U.block i := by
  obtain ⟨l,hl,hw'⟩ := U.cover w hw
  by_cases he : i.val = l
  · unfold block;rw [he];exact hw'
  exact ((U.sep _ i.property _ hl he _ hi _ hw').2 h).elim

theorem count (P : V m → Prop) [DecidablePred P] :
    ∑ i : ↥U.ids, ((U.block i).filter P).card = (A.filter P).card := by
  have he : A.filter P = univ.biUnion (fun i : ↥U.ids => (U.block i).filter P) := by
    ext v
    simp only [mem_biUnion,mem_univ,true_and,mem_filter]
    constructor
    · rintro ⟨hv,hp⟩
      obtain ⟨i,hi,hu⟩ := U.cover v hv
      exact ⟨⟨i,hi⟩,hu,hp⟩
    rintro ⟨i,hi,hp⟩;exact ⟨U.sub _ i.property hi,hp⟩
  rw [he,card_biUnion]
  exact fun i _ l _ hn => disjoint_left.mpr fun v hi hl =>
    hn (U.uniq (mem_filter.mp hi).1 (mem_filter.mp hl).1)

theorem edge_count : ∑ i : ↥U.ids, (internal G (U.block i)).card = (internal G A).card := by
  have he : internal G A = univ.biUnion (fun i : ↥U.ids => internal G (U.block i)) := by
    refine Subset.antisymm ?_ (biUnion_subset.mpr fun i _ => internal_mono G (U.sub _ i.property))
    intro e he
    induction e using Sym2.inductionOn with
    | _ v w =>
      obtain ⟨hv,hw,hg⟩ := edge_ends (G:=G) (S:=A) (inr_mem_disjSum.mpr he)
      obtain ⟨i,hi,hu⟩ := U.cover v hv
      exact mem_biUnion.mpr ⟨⟨i,hi⟩,mem_univ _,mem_inter.mpr ⟨(mem_inter.mp he).1,
        mk_mem_sym2_iff.mpr ⟨hu,U.closed (i:=⟨i,hi⟩) hu hw hg⟩⟩⟩
  rw [he,card_biUnion]
  intro i _ l _ hn
  apply disjoint_left.mpr
  intro e
  induction e using Sym2.inductionOn with
  | _ v w =>
    intro hi hl
    exact hn (U.uniq (mk_mem_sym2_iff.mp (mem_inter.mp hi).2).1
      (mk_mem_sym2_iff.mp (mem_inter.mp hl).2).1)

end Parts

end RandomTree.Supply.Box
