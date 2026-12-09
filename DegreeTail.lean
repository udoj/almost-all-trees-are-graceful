import EveryRoot

noncomputable section
open Finset SimpleGraph Filter
open scoped Classical Topology
namespace RandomTree.Prune

theorem affected_mass {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    (affected G k).card ≤ (k+2)^24 * mass G k := by
  let H := heavy G k
  have bound (r : ℕ) : (zone G r H).card ≤ (k+2)^r * mass G k := by
    induction r with
    | zero =>
      have h : zone G 0 H = H := by ext;simp [zone,Near]
      rw [h,pow_zero,one_mul]
      calc
        H.card = ∑ _v ∈ H, 1 := by simp
        _ ≤ mass G k := sum_le_sum fun i hi => by have := (mem_filter.mp hi).2;omega
    | succ r ih =>
      let A := zone G r H
      have hs : zone G (r+1) H ⊆ A ∪ A.biUnion (fun v => G.neighborFinset v) := by
        intro i hi
        obtain ⟨a,ha,hh⟩ := in_zone.mp hi
        rw [Near] at hh
        rcases hh with hh|⟨v,hv,he⟩
        · exact mem_union_left _ (in_zone.mpr ⟨a,ha,hh⟩)
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨v,in_zone.mpr ⟨a,ha,hv⟩,(G.mem_neighborFinset _ _).mpr he⟩)
      have he : (A.biUnion (fun v => G.neighborFinset v)).card ≤ A.card*k + mass G k := by
        refine card_biUnion_le.trans ?_
        simpa using cost_le G k A
      have hp : 1 ≤ (k+2)^r := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hh : mass G k ≤ (k+2)^r * mass G k := Nat.le_mul_of_pos_left _ hp
      refine ((card_le_card hs).trans (card_union_le _ _)).trans ?_
      rw [pow_succ',mul_assoc]
      change A.card ≤ _ at ih
      nlinarith only [he,ih,hh,Nat.mul_le_mul_right k ih]
  refine (card_le_card ?_).trans (bound 24)
  intro i hi
  obtain ⟨j,hj,hk⟩ := mem_selected.mp hi
  exact in_zone.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hk⟩,hj.symm⟩

end RandomTree.Prune

/-- The two sets in the hypotheses are ordinary vertex sets, counted
without multiplicity. The tail is a sum of degrees, not a vertex count. -/
theorem graceful_with_two_densities (k a : ℕ) (hk : 10 ≤ k) (ha : 1 ≤ a) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.IsTree →
      n ≤ a * (univ.filter (fun v => ∃ x y, G.Adj v x ∧ G.Adj x y ∧
        v ≠ y ∧ G.degree x = 2 ∧ G.degree y = 1)).card →
      n ≤ a * (univ.filter (fun v => 8 ≤ G.degree v)).card →
      D * (∑ v ∈ univ.filter (fun v => k < G.degree v), G.degree v) ≤ n →
      ∀ z, ∃ f : Equiv.Perm (Fin n), (f z).val = 0 ∧
        Set.BijOn (Sym2.lift ⟨fun i j => ((f i).val - ((f j).val : ℤ)).natAbs,
          fun i j => by dsimp;omega⟩) ↑G.edgeFinset (Set.Icc 1 (n-1)) := by
  obtain ⟨D,hD,h⟩ := RandomTree.Prune.two_densities k a hk ha
  refine ⟨D*(k+2)^24,Nat.one_le_iff_ne_zero.mpr (by positivity),?_⟩
  filter_upwards [h] with n hn
  intro G ht hp hq htail
  rw [mul_assoc] at htail
  open RandomTree RandomTree.Prune in
   exact RandomTree.edge_bijection ht (hn G ht
    (hp.trans (Nat.mul_le_mul_left _ (card_le_card (fun _ hi => mem_selected.mpr (mem_filter.mp hi).2))))
    (hq.trans (Nat.mul_le_mul_left _ (card_le_card (fun _ hi => mem_selected.mpr (mem_filter.mp hi).2))))
    ((Nat.mul_le_mul_left D (RandomTree.Prune.affected_mass G k)).trans htail))

#check graceful_with_two_densities
#print axioms graceful_with_two_densities
