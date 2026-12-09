import Graceful.ShapeBranch

noncomputable section
namespace RandomTree.Shapes
open Finset Function SimpleGraph Prune
open scoped Classical
variable {T : Type} {N : ℕ} {G H : SimpleGraph (Fin N)} {z u a b : Fin N}
    {S : Species T} {R : Rooted G z} {Q : Rooted H u} {f g : Fin N → T}

theorem child_iff : b ∈ children R a ↔ b ≠ z ∧ R.p b = a := by
  simp [children]

theorem child_depth (h : b ∈ children R a) : rank G z a < rank G z b := by
  obtain ⟨hn, rfl⟩ := child_iff.mp h
  exact R.decrease b hn

theorem branch_partition (R : Rooted G z) (v : Fin N) :
    (R.branch univ v).biUnion (children R) = (R.branch univ v).erase v := by
  ext i
  constructor
  · intro h
    obtain ⟨j,hj,hi⟩ := mem_biUnion.mp h
    have h₁ := (mem_filter.mp hj).2
    obtain ⟨hn,hp⟩ := child_iff.mp hi
    have hx := lt_of_le_of_lt h₁.dep (child_depth hi)
    exact mem_erase.mpr ⟨fun he => (ne_of_lt hx) (by rw [he]),
      mem_filter.mpr ⟨mem_univ _,.down h₁ hn hp⟩⟩
  intro h
  obtain ⟨hne,hm⟩ := mem_erase.mp h
  have hb := (mem_filter.mp hm).2
  have hn : i ≠ z := by
    cases hb with
    | here => exact (hne rfl).elim
    | down _ hi _ => exact hi
  exact mem_biUnion.mpr ⟨R.p i,mem_filter.mpr ⟨mem_univ _,hb.parent hne⟩,
    child_iff.mpr ⟨hn,rfl⟩⟩

theorem children_disjoint (R : Rooted G z) (s : Finset (Fin N)) :
    (s : Set (Fin N)).PairwiseDisjoint (children R) := by
  intro i _ j _ hij
  refine disjoint_left.mpr ?_
  intro v h₁ h₂
  exact hij ((child_iff.mp h₁).2.symm.trans (child_iff.mp h₂).2)

namespace Species

theorem Coding.branch_size (hc : S.Coding R f) (v : Fin N) :
    S.size (f v) = (R.branch univ v).card := by
  let A := R.branch univ v
  let w := S.size ∘ f
  have hv : v ∈ A := mem_filter.mpr ⟨mem_univ _,.here⟩
  have he (i : Fin N) : w i = (∑ u ∈ children R i, w u) + 1 := by
    change S.size (f i) = _
    rw [S.size_eq, hc, Multiset.map_map, sum_eq_multiset_sum]
  have hu := sum_congr (s₁:=A) rfl (fun i _ => he i)
  rw [sum_add_distrib,← sum_biUnion (children_disjoint R A),
    show A.biUnion (children R) = A.erase v from branch_partition R v,sum_const,
    smul_eq_mul,mul_one,← sum_erase_add _ w hv] at hu
  exact Nat.add_left_cancel hu

theorem Coding.root_size (hc : S.Coding R f) : S.size (f z) = N := by
  have he : R.branch univ z = univ := filter_true_of_mem fun i _ => Rooted.Below.all R i
  rw [hc.branch_size,he,card_univ,Fintype.card_fin]

def encode (S : Species T) (R : Rooted G z) (v : Fin N) : T :=
  S.root ((children R v).val.attach.map fun i => encode S R i.val)
termination_by (univ.sup (Prune.rank G z)) - Prune.rank G z v
decreasing_by
  have hi : i.val ∈ children R v := i.property
  have h₁ := child_depth hi
  have h₂ := le_sup (f:=Prune.rank G z) (mem_univ i.val)
  omega

theorem coding_exists (S : Species T) (R : Rooted G z) : ∃ f, S.Coding R f := by
  refine ⟨S.encode R,?_⟩
  intro v
  rw [encode,S.kids_root]
  change Multiset.map (S.encode R ∘ Subtype.val) _ = _
  rw [←Multiset.map_map,Multiset.attach_map_val]

theorem represents_exists (S : Species T) (G : SimpleGraph (Fin N)) (ht : G.IsTree)
    (z : Fin N) : ∃ x ∈ S.level N, S.Represents G z x := by
  obtain ⟨R⟩ := rooted ht z
  obtain ⟨f,hf⟩ := S.coding_exists R
  exact ⟨f z, S.mem_level.mpr hf.root_size, R, f, hf, rfl⟩

end Species
end RandomTree.Shapes
