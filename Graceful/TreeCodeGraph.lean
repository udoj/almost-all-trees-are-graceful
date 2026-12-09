import Graceful.TreeCodeGraft

/-! A finite parent function with a coding is a tree, with its specified
parent relation and the required code at the root. -/
noncomputable section
namespace RandomTree.Shapes
open Finset Function SimpleGraph Prune
open scoped Classical
variable {T : Type} {N : ℕ} {G H : SimpleGraph (Fin N)} {z u a b : Fin N}
    {S : Species T} {R : Rooted G z} {Q : Rooted H u} {f g : Fin N → T}

namespace Species
variable {x : T} {p : Fin N → Fin N}

def links (p : Fin N → Fin N) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ (p i = j ∨ p j = i)
  symm := fun _ _ h => ⟨h.1.symm,h.2.symm⟩
  loopless := fun _ h => h.1 rfl

namespace System
variable (h : S.System x z p f)
include h

theorem rise {i : Fin N} (hi : i ≠ z) : S.size (f i) < S.size (f (p i)) := by
  apply S.smaller
  rw [h.recurs]
  exact Multiset.mem_map_of_mem f (show i ∈ offspring z p (p i) from
    (by simp [offspring,hi]))

theorem adjacent {i : Fin N} (hi : i ≠ z) : (links p).Adj i (p i) :=
  ⟨fun he => (ne_of_lt (h.rise hi)) (congrArg (S.size ∘ f) he),Or.inl rfl⟩

theorem reaches (i : Fin N) : (links p).Reachable i z := by
  by_contra hi
  let B := univ.filter fun j => ¬ (links p).Reachable j z
  obtain ⟨j,hj,hm⟩ := exists_max_image B (S.size ∘ f) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hn : j ≠ z := fun he => (mem_filter.mp hj).2 (by rw [he])
  have hp : p j ∈ B := mem_filter.mpr ⟨mem_univ _,fun he =>
    (mem_filter.mp hj).2 ((h.adjacent hn).reachable.trans he)⟩
  exact (not_lt_of_ge (hm _ hp)) (h.rise hn)

theorem edges : (links p).edgeFinset = (univ.erase z).image (fun i => s(i,p i)) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [mem_edgeFinset,mem_edgeSet,mem_image]
    constructor
    · intro a
      have hn : i ≠ j := a.1
      rcases a.2 with ha|ha
      · refine ⟨i,mem_erase.mpr ⟨?_,mem_univ _⟩,by rw [ha]⟩
        rintro rfl; exact hn (h.top.symm.trans ha)
      refine ⟨j,mem_erase.mpr ⟨?_,mem_univ _⟩,by rw [ha,Sym2.eq_swap]⟩
      rintro rfl; exact hn (ha.symm.trans h.top)
    rintro ⟨k,hk,he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.adjacent (mem_erase.mp hk).1
    exact (h.adjacent (mem_erase.mp hk).1).symm

theorem tree : (links p).IsTree := by
  haveI : Nonempty (Fin N) := ⟨z⟩
  apply isTree_iff_connected_and_card.mpr
  refine ⟨⟨fun i j => (h.reaches i).trans (h.reaches j).symm⟩,?_⟩
  rw [Nat.card_eq_fintype_card,← edgeFinset_card,h.edges,Nat.card_eq_fintype_card,
    card_image_of_injOn,card_erase_add_one (mem_univ z),card_univ]
  intro i hi j hj hij
  rcases Sym2.eq_iff.mp hij with hh|⟨h₁,h₂⟩
  · exact hh.1
  have ha := h.rise (mem_erase.mp hi).1
  have hb := h.rise (mem_erase.mp hj).1
  rw [h₂] at ha
  rw [←h₁] at hb
  exact (lt_asymm ha hb).elim

theorem same (R : Rooted (links p) z) : R.p = p := by
  funext i
  by_contra hi
  let B := univ.filter fun j => R.p j ≠ p j
  obtain ⟨j,hj,hm⟩ := exists_max_image B (S.size ∘ f) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hj' := (mem_filter.mp hj).2
  have hn : j ≠ z := fun he => hj' (by rw [he,R.top,h.top])
  have hp := (R.all (h.adjacent hn)).resolve_left hj'
  have hu : R.p (p j) = p (p j) := by
    by_contra he
    exact (not_lt_of_ge (hm _ (mem_filter.mpr ⟨mem_univ _,he⟩))) (h.rise hn)
  have he := hu.symm.trans hp
  by_cases ht : p j = z
  · rw [ht,h.top] at he;exact hn he.symm
  have hr := h.rise ht
  rw [he] at hr
  exact lt_asymm hr (h.rise hn)

theorem realizes : S.Represents (links p) z x := by
  obtain ⟨R⟩ := rooted h.tree z
  refine ⟨R,f,?_,h.code⟩
  intro i
  have he : children R i = offspring z p i := by
    ext j
    simp only [children,offspring,mem_filter,h.same R]
  rw [he];exact h.recurs i

end System

theorem realizes (S : Species T) (x : T) (hx : x ∈ S.level N) :
    ∃ (G : SimpleGraph (Fin N)) (z : Fin N), G.IsTree ∧ S.Represents G z x := by
  obtain ⟨V,iV,v,p,f,h⟩ := S.has_system x
  let e := Fintype.equivFinOfCardEq (h.count.trans (S.mem_level.mp hx))
  exact ⟨_,_,(change_ground h e).tree,(change_ground h e).realizes⟩

end Species
end RandomTree.Shapes
