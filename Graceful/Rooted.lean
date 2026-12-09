import Graceful.CutEdges

/-! Orient all edges toward a specified vertex. The rank also orders a forest
so that every vertex has at most one earlier neighbour. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function
open scoped Classical
variable {N : ℕ} {G : SimpleGraph (Fin N)} {z a b c : Fin N}

def rank (G : SimpleGraph (Fin N)) (z i : Fin N) : ℕ :=
  sInf (Set.range (SimpleGraph.Walk.length : G.Walk i z → ℕ))

structure Rooted (G : SimpleGraph (Fin N)) (z : Fin N) where
  p : Fin N → Fin N
  top : p z = z
  decrease : ∀ i, i ≠ z → rank G z (p i) < rank G z i
  step : ∀ i, i ≠ z → G.Adj i (p i)
  all : ∀ {i j}, G.Adj i j → p i = j ∨ p j = i

theorem rooted (ht : G.IsTree) (z : Fin N) : Nonempty (Rooted G z) := by
  have down (i) : ∃ j, (i = z → j = z) ∧
      (i ≠ z → G.Adj i j ∧ rank G z j < rank G z i) := by
    by_cases hi : i = z
    · exact ⟨z,fun _ => rfl,fun he => (he hi).elim⟩
    have hm : rank G z i ∈ Set.range (SimpleGraph.Walk.length : G.Walk i z → ℕ) :=
      Nat.sInf_mem (Set.range_nonempty_iff_nonempty.mpr (ht.1 i z))
    obtain ⟨w,hw⟩ := hm
    cases w with
    | nil => exact (hi rfl).elim
    | @cons _ j _ ha w =>
      refine ⟨j,fun he => (hi he).elim,fun _ => ⟨ha,?_⟩⟩
      rw [← hw,Walk.length_cons]
      exact Nat.lt_succ_of_le (Nat.sInf_le ⟨w,rfl⟩)
  choose p hp using down
  have hd (i) (hi : i ≠ z) := ((hp i).2 hi).2
  have hs (i) (hi : i ≠ z) := ((hp i).2 hi).1
  let E := (univ.erase z).image fun i => s(i,p i)
  have he : E ⊆ G.edgeFinset := by
    intro e h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_edgeFinset.mpr (G.mem_edgeSet.mpr (hs i (mem_erase.mp hi).1))
  have hu : E = G.edgeFinset := by
    refine eq_of_subset_of_card_le he ?_
    have hc := ht.card_edgeFinset
    rw [Fintype.card_fin] at hc
    unfold E
    rw [card_image_of_injOn,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]
    · omega
    intro i hi j hj hh
    rcases Sym2.eq_iff.mp hh with h|⟨h,h'⟩
    · exact h.1
    have h₁ := hd i (mem_erase.mp hi).1
    have h₂ := hd j (mem_erase.mp hj).1
    rw [h'] at h₁
    rw [← h] at h₂
    omega
  refine ⟨⟨p,(hp z).1 rfl,hd,hs,?_⟩⟩
  intro i j hij
  have hm := mem_edgeFinset.mpr (G.mem_edgeSet.mpr hij)
  rw [← hu] at hm
  obtain ⟨k,_,hk⟩ := mem_image.mp hm
  rcases Sym2.eq_iff.mp hk with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact Or.inl h
  exact Or.inr h

def internal (G : SimpleGraph (Fin N)) (A : Finset (Fin N)) :=
  G.edgeFinset ∩ A.sym2

namespace Rooted
variable (R : Rooted G z)
include R

theorem first (h : G.Adj z a) : R.p a = z :=
  (R.all h).resolve_left fun he => h.ne (R.top.symm.trans he)

theorem next (h : G.Adj z a) (h' : G.Adj a b) (hb : b ≠ z) : R.p b = a :=
  (R.all h').resolve_left fun he => hb (he.symm.trans (R.first h))

theorem bound {A : Finset (Fin N)} (hz : z ∈ A) : (internal G A).card ≤ A.card - 1 := by
  have h : internal G A ⊆ (A.erase z).image (fun i => s(i,R.p i)) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨h₁,h₂⟩ := mem_inter.mp he
      obtain ⟨hi,hj⟩ := mk_mem_sym2_iff.mp h₂
      have ha := G.mem_edgeSet.mp (mem_edgeFinset.mp h₁)
      rcases R.all ha with hh|hh
      · have hn : i ≠ z := fun h => ha.ne (by rw [h] at hh ⊢; exact R.top.symm.trans hh)
        exact mem_image.mpr ⟨i,mem_erase.mpr ⟨hn,hi⟩,by rw [hh]⟩
      have hn : j ≠ z := fun h => ha.ne.symm (by rw [h] at hh ⊢; exact R.top.symm.trans hh)
      exact mem_image.mpr ⟨j,mem_erase.mpr ⟨hn,hj⟩,by rw [hh,Sym2.eq_swap]⟩
  exact (card_le_card h).trans (card_image_le.trans (card_erase_of_mem hz).le)

theorem last {A : Finset (Fin N)} (hA : A.Nonempty) :
    ∃ v ∈ A, ∀ w ∈ A, G.Adj v w → w = R.p v := by
  obtain ⟨v,hv,hm⟩ := exists_max_image A (rank G z) hA
  refine ⟨v,hv,?_⟩
  intro w hw ha
  rcases R.all ha with h|h
  · exact h.symm
  have hn : w ≠ z := by
    rintro rfl
    exact ha.ne (h.symm.trans R.top)
  have hd := R.decrease w hn
  rw [h] at hd
  exact (not_lt_of_ge (hm w hw) hd).elim

end Rooted
end RandomTree.Prune
