import Graceful.RegionRank

noncomputable section
namespace RandomTree.Shapes.Species
open Finset Filter SimpleGraph Prune
open scoped Classical Topology
variable {T : Type} {S : Species T} {N : ℕ} {G : SimpleGraph (Fin N)} {z a b v : Fin N}
    {R : Rooted G z} {f : Fin N → T} {L : ℕ}

/-- A child below a stopping vertex is the root of a removable branch.
The stopping test is applied only from depth three onwards. -/
def stopper (S : Species T) (_R : Rooted G z) (f : Fin N → T) (L : ℕ) (v : Fin N) : Prop :=
  3 ≤ Prune.rank G z v ∧ (S.kids (f v)).card = 1 ∧ S.size (f v) ≤ L+1

def outside (S : Species T) (R : Rooted G z) (f : Fin N → T) (L : ℕ) : Finset (Fin N) :=
  univ.filter fun v => ∃ c, c ≠ z ∧ S.stopper R f L (R.p c) ∧ R.Below c v

theorem mem_outside : v ∈ S.outside R f L ↔
    ∃ c, c ≠ z ∧ S.stopper R f L (R.p c) ∧ R.Below c v := by
  simp [outside]

theorem outside_lower (h : a ∈ S.outside R f L) (hv : R.Below a v) :
    v ∈ S.outside R f L := by
  obtain ⟨c,hn,hs,hc⟩ := mem_outside.mp h
  exact mem_outside.mpr ⟨c,hn,hs,hc.trans hv⟩

theorem outside_deep (h : a ∈ S.outside R f L) : 3 < Prune.rank G z a := by
  obtain ⟨c,hn,hs,hc⟩ := mem_outside.mp h
  exact lt_of_le_of_lt hs.1 (lt_of_lt_of_le (R.decrease c hn) hc.dep)

theorem Coding.few_children (hc : S.Coding R f) (a : Fin N) :
    (S.kids (f a)).card = (children R a).card := by
  rw [hc,Multiset.card_map];rfl

theorem Coding.outside_boundary (hc : S.Coding R f) (v : Fin N)
    (hv : v ∉ S.outside R f L) :
    ∃ a, ∀ i ∈ S.outside R f L, G.Adj v i → i = a := by
  have only (i) (hi : i ∈ S.outside R f L) (he : G.Adj v i) :
      i ∈ children R v ∧ S.stopper R f L v := by
    obtain ⟨c,hn,hs,h⟩ := mem_outside.mp hi
    obtain ⟨rfl,hv'⟩ := h.boundary he.symm (fun h' => hv (mem_outside.mpr ⟨c,hn,hs,h'⟩))
    exact ⟨child_iff.mpr ⟨hn,hv'.symm⟩,hv'.symm ▸ hs⟩
  by_cases h : ∃ i ∈ S.outside R f L, G.Adj v i
  · obtain ⟨a,ha,he⟩ := h
    have ho := only a ha he
    have hh : (children R v).card ≤ 1 := (hc.few_children v).symm.trans_le ho.2.2.1.le
    exact ⟨a,fun i hi he' => card_le_one.mp hh i (only i hi he').1 a ho.1⟩
  exact ⟨v,fun i hi he => (h ⟨i,hi,he⟩).elim⟩

theorem Coding.outside_small (hc : S.Coding R f) (L : ℕ) :
    Small G (S.outside R f L) L := by
  intro v hv
  let C := univ.filter fun c => c ≠ z ∧ S.stopper R f L (R.p c) ∧ R.Below c v
  have hx : C.Nonempty := by
    obtain ⟨i,hi⟩ := mem_outside.mp hv
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨a,ha,hm⟩ := exists_min_image C (Prune.rank G z) hx
  obtain ⟨hn,hs,h⟩ := (mem_filter.mp ha).2
  have hroot : R.p a ∉ S.outside R f L := by
    intro hp
    obtain ⟨i,hi,ht,hh⟩ := mem_outside.mp hp
    have hi' : i ∈ C := mem_filter.mpr ⟨mem_univ _,hi,ht,
      (Rooted.Below.down hh hn rfl).trans h⟩
    exact (not_le_of_gt (R.decrease a hn)) ((hm i hi').trans hh.dep)
  refine ⟨R.branch univ a,?_,mem_filter.mpr ⟨mem_univ _,h⟩,?_,?_⟩
  · intro i hi
    exact mem_outside.mpr ⟨a,hn,hs,(mem_filter.mp hi).2⟩
  · rw [← hc.branch_size]
    have hh := hc.child_size (child_iff.mpr ⟨hn,rfl⟩ : a ∈ children R (R.p a))
    exact Nat.le_of_lt_succ (lt_of_lt_of_le hh hs.2.2)
  intro i hi j hj he
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra h'
  have hji := ((mem_filter.mp hi).2.boundary he h').2
  exact hroot (hji ▸ hj)

theorem Coding.make_region (hc : S.Coding R f) (ht : G.IsTree) (L k : ℕ) :
    Region G z (S.outside R f L) L k :=
  ⟨hc.outside_small L,fun _ hi he => not_le_of_gt (outside_deep hi) (depth_near ht he),
    fun v hv _ => hc.outside_boundary v hv⟩

end RandomTree.Shapes.Species
