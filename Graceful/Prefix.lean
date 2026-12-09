import Graceful.TableLabels

/-! The periodic construction on the tree. The interval of prescribed
differences grows by 28 for each row of the table. -/
noncomputable section
namespace RandomTree.Prune
open Finset Function SimpleGraph
open scoped Classical
variable {N n k : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N}

structure Prefix (H : Start G z) (Q : Finset (Fin N)) (n : ℕ) where
  X : Piece G
  contains : H.A ⊆ X.A
  inside : X.A ⊆ H.A ∪ zone G 2 Q
  extendsStart : Set.EqOn X.f H.f ↑H.A
  extreme : Disjoint X.pos (middle N)
  interval : X.dif = Icc (N-(4+28*n)) (N-1)
  high : ∀ m ∈ X.dif, 3*N < 4*m
  positions : ∃ p, ∀ x ∈ X.pos, x ∈ H.piece.pos ∨ ∃ i : Periodic.Entry n,
    x = Periodic.value z p (Periodic.hub i) ∨ x = Periodic.value z p (Periodic.endpt i)

namespace Periodic
open Pendant.Table

theorem start_extreme (H : Start G z) (h : 100 ≤ N) :
    Disjoint H.piece.pos (middle N) := by
  apply disjoint_left.mpr
  intro x hx hm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hs : (H.f i).val ∈ used H.A H.f := mem_image_of_mem _ hi
  rw [H.positions,Prune.slots] at hs
  obtain ⟨hl,hu⟩ := (mem_filter.mp hm).2
  change N ≤ 4*(H.f i).val at hl
  change 4*(H.f i).val ≤ 3*N at hu
  simp only [mem_insert,mem_singleton] at hs
  split_ifs at hs <;> omega

theorem top_range (h : 100 ≤ N) (m : ℕ) :
    m ∈ topFour N ↔ N-4 ≤ m ∧ m ≤ N-1 := by
  simp only [topFour,mem_insert,mem_singleton];omega

theorem gap_range (P : StarList N (Entry n)) (hm : 128*n+100 ≤ N)
    (hgap : ∀ i, P.gap i = N-1-offset i) :
    topFour N ∪ P.bases.biUnion P.lens = Icc (N-(4+28*n)) (N-1) := by
  ext m
  rw [mem_union,top_range (by omega),mem_Icc]
  constructor
  · rintro (h|h)
    · omega
    obtain ⟨c,hc,h⟩ := mem_biUnion.mp h
    obtain ⟨i,rfl,_⟩ := P.lens_owner hc h
    rw [hgap]
    have := offset_bounds i
    omega
  intro h
  by_cases ht : N-4 ≤ m
  · exact Or.inl ⟨ht,h.2⟩
  obtain ⟨j,hj,i,hi,_⟩ := all_offsets false (N-1) n (N-1-m) (by omega) (by omega) (by omega)
  let e : Entry n := (⟨j,hj⟩,i)
  have he : P.gap e = m := by
    rw [hgap,show offset e = N-1-m from hi];omega
  exact Or.inr (mem_biUnion.mpr ⟨P.owner e,P.owner_mem e,he ▸ P.gap_mem e⟩)

theorem prefix_at (ht : G.IsTree) (H : Start G z) {Q : Finset (Fin N)}
    (hq : Separated G z k Q) (hd : ∀ v ∈ Q, 8 ≤ G.degree v)
    (hn : 0 < n) (hm : 128*n+100 ≤ N) (hs : 28*n ≤ Q.card) :
    Nonempty (Prefix H Q n) := by
  obtain ⟨p,hp⟩ : ∃ p : Bool, H.p = if p then 2 else 1 := by
    rcases H.cases with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  obtain ⟨P,hc,hh⟩ := make z p hn hm
  have hgap (i) : P.gap i = N-1-offset i := by rw [StarList.gap,hc,hh,exact_gap z p hm i]
  have hcap : P.bases.card ≤ Q.card := by
    apply le_trans _ hs
    apply card_image_le.trans
    apply (card_le_univ _).trans
    simp [Entry,Col,mul_comm]
  have hlabels (c) (hc' : c ∈ P.bases) (x) (hx : x ∈ P.labels c) :
      x ∉ H.piece.pos ∧ x ∉ middle N := by
    have h₁ : ∃ a, x = value z p a ∧ Inside n a ∧ a ≠ L 1 := by
      rcases P.label_owner hc' hx with h|⟨i,hi,_⟩
      · obtain ⟨i,_,hi⟩ := mem_image.mp hc'
        exact ⟨hub i,h.trans (hi.symm.trans (hc i)),(inside i).1,(avoids i.1 i.2).1⟩
      exact ⟨endpt i,hi.symm.trans (hh i),(inside i).2,(avoids i.1 i.2).2⟩
    obtain ⟨a,rfl,ha,hf⟩ := h₁
    refine ⟨?_,central_exclusion z p hm ha⟩
    intro h
    obtain ⟨j,hj,hj'⟩ := mem_image.mp h
    have hv : (value z p a).val ∈ used H.A H.f :=
      mem_image.mpr ⟨j,hj,congrArg Fin.val hj'⟩
    rw [H.positions,hp] at hv
    exact earlier z p hm ha hf hv
  have hl (c) (h : c ∈ P.bases) : Disjoint H.piece.pos (P.labels c) :=
    disjoint_right.mpr fun x hx => (hlabels c h x hx).1
  have hdif : H.piece.dif = topFour N := H.edges
  have he (c) (h : c ∈ P.bases) : Disjoint H.piece.dif (P.lens c) := by
    apply disjoint_right.mpr
    intro m h₁ h₂
    obtain ⟨i,rfl,_⟩ := P.lens_owner h h₁
    rw [hdif,top_range (by omega),hgap] at h₂
    have := offset_bounds i
    omega
  obtain ⟨X,h₁,h₂,h₃,h₄,h₅⟩ := P.install ht H hq hd hcap hl he
  rw [hdif,gap_range P hm hgap] at h₅
  refine ⟨⟨X,h₁,h₂,h₃,?_,h₅,?_,?_⟩⟩
  · rw [h₄,disjoint_union_left]
    refine ⟨start_extreme H (by omega),disjoint_left.mpr ?_⟩
    intro x hx
    obtain ⟨c,hu,hx'⟩ := mem_biUnion.mp hx
    exact (hlabels c hu x hx').2
  · intro m h
    rw [h₅,mem_Icc] at h
    omega
  refine ⟨p,?_⟩
  rw [h₄]
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · exact Or.inl hx
  right
  obtain ⟨c,hu,hx'⟩ := mem_biUnion.mp hx
  rcases P.label_owner hu hx' with he|⟨i,hi,_⟩
  · obtain ⟨i,_,hi⟩ := mem_image.mp hu
    exact ⟨i,.inl (he.trans (hi.symm.trans (hc i)))⟩
  exact ⟨i,.inr (hi.symm.trans (hh i))⟩

end Periodic
end RandomTree.Prune
