import Graceful.ShapeOrder
import Graceful.ShapeStats
import Graceful.TreeCodeBranch

noncomputable section
namespace RandomTree.Shapes.Species
open Finset Filter SimpleGraph Prune
open scoped Classical Topology
variable {T : Type} {S : Species T} {N : ℕ} {G : SimpleGraph (Fin N)} {z a b v : Fin N}
    {R : Rooted G z} {f : Fin N → T} {L : ℕ}

/-- The total number of occurrences can be computed by cancelling the
contributions of all nonroot vertices against the child sums. -/
theorem Coding.hits_count (hc : S.Coding R f) (H : T) :
    S.hits H (f z) = (univ.filter fun i => f i = H).card := by
  let w := S.hits H ∘ f
  have he (i : Fin N) : w i = (∑ u ∈ children R i, w u) + if f i = H then 1 else 0 := by
    change S.hits H (f i) = _
    rw [S.hits_eq, hc, Multiset.map_map, sum_eq_multiset_sum]
  have hh : univ.biUnion (children R) = univ.erase z := by
    have he' : R.branch univ z = univ := filter_true_of_mem fun i _ => Rooted.Below.all R i
    simpa only [he'] using branch_partition R z
  have hu := sum_congr (s₁:=univ) rfl (fun i _ => he i)
  rw [sum_add_distrib,← sum_biUnion (children_disjoint R univ),hh,
    ← sum_filter, sum_const, smul_eq_mul,mul_one,← sum_erase_add _ w (mem_univ z)] at hu
  exact Nat.add_left_cancel hu

theorem root_depth (G : SimpleGraph (Fin N)) (z : Fin N) : Prune.rank G z z = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (s:=Set.range (SimpleGraph.Walk.length :
    G.Walk z z → ℕ)) ⟨.nil,rfl⟩)

theorem depth_step (ht : G.IsTree) (h : G.Adj a b) :
    Prune.rank G z b ≤ Prune.rank G z a+1 := by
  have hm : Prune.rank G z a ∈ Set.range (SimpleGraph.Walk.length : G.Walk a z → ℕ) :=
    Nat.sInf_mem (Set.range_nonempty_iff_nonempty.mpr (ht.1 a z))
  obtain ⟨w,hw⟩ := hm
  rw [← hw]
  exact Nat.sInf_le ⟨w.cons h.symm, Walk.length_cons _ _⟩

theorem child_depth_eq (ht : G.IsTree) (h : b ∈ children R a) :
    Prune.rank G z b = Prune.rank G z a + 1 := by
  have hd := child_depth h
  obtain ⟨hn,rfl⟩ := child_iff.mp h
  exact Nat.le_antisymm (depth_step ht (R.step b hn).symm) hd

theorem depth_near (ht : G.IsTree) {n : ℕ} (h : Near G n z a) :
    Prune.rank G z a ≤ n := by
  induction n generalizing a with
  | zero =>
    change z = a at h
    subst a
    exact (root_depth _ _).le
  | succ n ih =>
    rw [Near] at h
    rcases h with h|⟨v,hv,he⟩
    · exact Nat.le_succ_of_le (ih h)
    exact (depth_step ht he).trans (Nat.succ_le_succ (ih hv))

theorem Coding.child_size (hc : S.Coding R f) (h : b ∈ children R a) :
    S.size (f b) < S.size (f a) := by
  apply S.smaller
  rw [hc]
  exact Multiset.mem_map_of_mem _ h

theorem Coding.le_size (hc : S.Coding R f) (h : R.Below a b) :
    S.size (f b) ≤ S.size (f a) := by
  induction h with
  | here => exact le_rfl
  | @down i j _ hz hp ih =>
    have h' : j ∈ children R i := child_iff.mpr ⟨hz,hp⟩
    exact (hc.child_size h').le.trans ih

theorem Coding.equal_size (hc : S.Coding R f) (h : R.Below a b)
    (he : f a = f b) : a = b := by
  cases h with
  | here => rfl
  | @down i j h' hz hp =>
    have hj : b ∈ children R i := child_iff.mpr ⟨hz,hp⟩
    exact (not_le_of_gt (hc.child_size hj) (he ▸ hc.le_size h' : S.size (f i) ≤ S.size (f b))).elim

theorem comparable_below (ha : R.Below a v) (hb : R.Below b v) :
    R.Below a b ∨ R.Below b a := by
  induction ha with
  | here => exact .inr hb
  | @down i j h hz hp ih =>
    by_cases he : j = b
    · exact Or.inl (he ▸ (.down h hz hp : R.Below a j))
    exact ih (hp ▸ hb.parent he)

theorem Coding.equal_roots (hc : S.Coding R f) (ha : R.Below a v) (hb : R.Below b v)
    (he : f a = f b) : a = b := by
  rcases comparable_below ha hb with h|h
  · exact hc.equal_size h he
  exact (hc.equal_size h he.symm).symm

end RandomTree.Shapes.Species
