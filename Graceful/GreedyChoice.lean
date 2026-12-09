import Graceful.GreedyStep

noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function
open scoped Classical
variable {N K : ℕ} {G : SimpleGraph (Fin N)} {A B C W P : Finset (Fin N)} {D : Finset ℕ}
    {f g : Fin N → Fin N} {x v : Fin N}

def blocked (B : Finset (Fin N)) (D : Finset ℕ) :=
  B.biUnion fun b => D.biUnion fun d => univ.filter fun x => distLabel x b = d

theorem same_gap (y : Fin N) (d : ℕ) :
    (univ.filter fun x => distLabel x y = d).card ≤ 2 := by
  let f := fun x : Fin N => decide (x.val ≤ y.val)
  refine (card_le_card_of_injOn (t:=univ) f (fun _ _ => mem_univ _) ?_).trans (by simp)
  intro i hi j hj he
  have h := (mem_filter.mp hi).2
  have h' := (mem_filter.mp hj).2
  simp only [f,decide_eq_decide] at he
  unfold distLabel at h h'
  exact Fin.ext (by omega)

theorem blocked_count (B : Finset (Fin N)) (D : Finset ℕ) :
    (blocked B D).card ≤ 2*B.card*D.card := by
  unfold blocked
  apply card_biUnion_le.trans
  apply le_trans (sum_le_sum fun i _ =>
    card_biUnion_le.trans (sum_le_sum fun d _ => same_gap i d))
  simp only [sum_const,smul_eq_mul]
  exact le_of_eq (by ring)

theorem choose_fresh (h : Extension G A B f g P D)
    (hp : Disjoint P (A.image f)) (hd : Disjoint D (lengths G A f))
    (hc : (B \ A).card + 2*C.card*(internal G B \ internal G A).card <
      (candidates P D C).card) :
    ∃ x ∈ candidates P D C, x ∉ B.image g ∧ ∀ i ∈ C, distLabel x i ∉ lengths G B g := by
  let M := (internal G B \ internal G A).image (partialLength g)
  let U := (B \ A).image g ∪ blocked C M
  have hu : U.card < (candidates P D C).card :=
    lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add card_image_le
      ((blocked_count _ _).trans (Nat.mul_le_mul_left _ card_image_le)))) hc
  obtain ⟨x,hx,hn⟩ := not_subset.mp
    (show ¬ candidates P D C ⊆ U from fun hh => not_le_of_gt hu (card_le_card hh))
  obtain ⟨ha,hb,_⟩ := mem_filter.mp hx
  refine ⟨x,hx,?_,?_⟩
  · intro hh
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    by_cases hm : i ∈ A
    · exact disjoint_left.mp hp ha (mem_image.mpr ⟨i,hm,(h.agree hm).symm⟩)
    exact hn (mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,hm⟩)))
  intro i hi hh
  obtain ⟨e,he,he'⟩ := mem_image.mp hh
  by_cases hm : e ∈ internal G A
  · exact disjoint_left.mp hd (hb i hi)
      (mem_image.mpr ⟨e,hm,(same_length G h.agree hm).symm.trans he'⟩)
  exact hn (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr
    ⟨_,mem_image_of_mem _ (mem_sdiff.mpr ⟨he,hm⟩),mem_filter.mpr ⟨mem_univ _,he'.symm⟩⟩⟩))

end RandomTree.Prune
