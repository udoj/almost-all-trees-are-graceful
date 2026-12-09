import Graceful.RegionFringe

noncomputable section
namespace RandomTree.Shapes.Species
open Finset Filter SimpleGraph Prune
open scoped Classical Topology
variable {T : Type} {S : Species T} {N : ℕ} {G : SimpleGraph (Fin N)} {z a b v : Fin N}
    {R : Rooted G z} {f : Fin N → T} {L : ℕ}

/-- The recursion in the code agrees with the stopping rule on the
graph. We need only an upper bound on the size of the visited set. -/
theorem Coding.visit_bound (hc : S.Coding R f) (ht : G.IsTree) (L : ℕ) :
    N - (S.outside R f L).card ≤ S.delay L 3 (f z) := by
  let W := S.outside R f L
  let U := univ \ W
  let C := fun v => children R v ∩ U
  let w := fun v => S.delay L (3 - Prune.rank G z v) (f v)
  have hz : z ∈ U := by
    refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
    have hd := outside_deep h
    rw [root_depth] at hd
    omega
  have hu : U.biUnion C = U.erase z := by
    ext i
    constructor
    · intro h
      obtain ⟨v,_,h'⟩ := mem_biUnion.mp h
      exact mem_erase.mpr ⟨(child_iff.mp (mem_inter.mp h').1).1,(mem_inter.mp h').2⟩
    intro h
    obtain ⟨hi,hv⟩ := mem_erase.mp h
    refine mem_biUnion.mpr ⟨R.p i,mem_sdiff.mpr ⟨mem_univ _,?_⟩,
      mem_inter.mpr ⟨child_iff.mpr ⟨hi,rfl⟩,hv⟩⟩
    intro hm
    exact (mem_sdiff.mp hv).2 (outside_lower hm (.down .here hi rfl))
  have hp : (U : Set (Fin N)).PairwiseDisjoint C := by
    intro i hi j hj hne
    exact Disjoint.mono inter_subset_left inter_subset_left (children_disjoint R U hi hj hne)
  have hd (i : Fin N) : (∑ v ∈ C i, w v) + 1 ≤ w i := by
    by_cases hs : S.stopper R f L i
    · have he : C i = ∅ := by
        refine eq_empty_iff_forall_not_mem.mpr ?_
        intro j hj
        obtain ⟨hj',hju⟩ := mem_inter.mp hj
        obtain ⟨hn,hj''⟩ := child_iff.mp hj'
        exact (mem_sdiff.mp hju).2 (mem_outside.mpr ⟨j,hn,hj''.symm ▸ hs,.here⟩)
      change _ ≤ S.delay L (3-Prune.rank G z i) (f i)
      rw [he,sum_empty,Nat.sub_eq_zero_of_le hs.1,delay,span_eq,if_pos hs.2]
    have hrec : w i = (((S.kids (f i)).map (S.delay L (3-(Prune.rank G z i+1)))).sum) + 1 := by
      unfold w
      by_cases hi : 3 ≤ Prune.rank G z i
      · have hn : ¬ ((S.kids (f i)).card = 1 ∧ S.size (f i) ≤ L+1) :=
          fun h => hs ⟨hi,h⟩
        rw [Nat.sub_eq_zero_of_le hi,Nat.sub_eq_zero_of_le (Nat.le_succ_of_le hi),
          delay,span_eq,if_neg hn]
      rw [show 3 - Prune.rank G z i = (3 - (Prune.rank G z i+1))+1 by omega,delay]
    rw [hrec,hc,Multiset.map_map,← sum_eq_multiset_sum]
    apply Nat.add_le_add_right
    apply le_trans (sum_le_sum_of_subset (inter_subset_left : C i ⊆ children R i))
    apply le_of_eq
    refine sum_congr rfl ?_
    intro v hv
    unfold w
    rw [child_depth_eq ht hv]
    rfl
  have hh := sum_le_sum (s:=U) fun i _ => hd i
  rw [sum_add_distrib,←sum_biUnion hp,hu, sum_const,smul_eq_mul,mul_one,
    ←sum_erase_add _ w hz] at hh
  have hw : U.card ≤ w z := Nat.le_of_add_le_add_left hh
  have hx : U.card + W.card = univ.card := card_sdiff_add_card_eq_card (subset_univ W)
  rw [card_univ,Fintype.card_fin] at hx
  change U.card ≤ S.delay L (3 - Prune.rank G z z) (f z) at hw
  rw [root_depth,Nat.sub_zero] at hw
  exact le_trans (by change N-W.card ≤ U.card;omega) hw

end RandomTree.Shapes.Species
