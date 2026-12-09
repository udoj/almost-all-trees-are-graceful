import Graceful.RateLimits

/-! An order bound also bounds the number of edges still to receive a length. -/
noncomputable section
namespace RandomTree.Shapes
open Finset SimpleGraph Function Filter Prune
open scoped Classical Topology
variable {N k t L r b : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N}
    {A W Z : Finset (Fin N)}

/-- At vertices of degree greater than k, all but at most one of the
already labelled neighbours lie in a common small set. -/
theorem order (ht : G.IsTree) (z : Fin N) (hz : Z.card + 2 ≤ k)
    (h : ∀ v ∈ W, v ∉ A → k < G.degree v → ∃ a, ∀ i ∈ A, G.Adj v i → i ∈ Z ∨ i = a) :
    Orderable G A W k := by
  obtain ⟨R⟩ := rooted ht z
  intro B hb _ hn
  obtain ⟨v,hv,ho⟩ := R.last hn
  refine ⟨v,hv,?_⟩
  by_cases hv' : G.degree v ≤ k
  · exact (card_le_card (inter_subset_right (s₁:=B.erase v))).trans hv'
  obtain ⟨hm,ha⟩ := mem_sdiff.mp hv
  obtain ⟨a,had⟩ := h v (hb hm) ha (lt_of_not_ge hv')
  have hs : previous G (B.erase v) v ⊆ insert (R.p v) (insert a Z) := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    have he := (G.mem_neighborFinset _ _).mp h₂
    by_cases hu : i ∈ A
    · exact mem_insert_of_mem (mem_insert.mpr (had i hu he).symm)
    exact mem_insert.mpr (Or.inl (ho i (mem_sdiff.mpr ⟨(mem_erase.mp h₁).2,hu⟩) he))
  exact (card_le_card hs).trans ((card_insert_le _ _).trans
    (by have := card_insert_le a Z;omega))

theorem edge_loss (h : Orderable G A W k) (ha : A ⊆ W) :
    (internal G W).card ≤ (internal G A).card + (W.card-A.card)*k := by
  induction W using Finset.strongInductionOn with
  | _ B ih =>
    by_cases hh : B ⊆ A
    · exact (card_le_card (internal_mono G hh)).trans (Nat.le_add_right ..)
    obtain ⟨i,hi,hi'⟩ := not_subset.mp hh
    obtain ⟨v,hv,hk⟩ := h B Subset.rfl ha ⟨i,mem_sdiff.mpr ⟨hi,hi'⟩⟩
    obtain ⟨hv',hn⟩ := mem_sdiff.mp hv
    have hs : A ⊆ B.erase v := fun j hj => mem_erase.mpr ⟨fun he => hn (he ▸ hj),ha hj⟩
    have hl := ih (B.erase v) (erase_ssubset hv') (fun C hc => h C (hc.trans (erase_subset ..))) hs
    have hu : internal G B ⊆ internal G (B.erase v) ∪
        (previous G (B.erase v) v).image (fun j => s(v,j)) := by
      intro e he
      have he' : e ∈ internal G (insert v (B.erase v)) := by rwa [insert_erase hv']
      rcases old_or_new he' with hu|⟨j,hj,rfl⟩
      · exact mem_union_left _ hu
      exact mem_union_right _ (mem_image_of_mem _ hj)
    have hd : B.card-A.card = ((B.erase v).card-A.card)+1 := by
      have := card_le_card hs
      have := card_erase_add_one hv'
      omega
    rw [hd,add_mul,one_mul]
    exact ((card_le_card hu).trans (card_union_le _ _)).trans
      ((Nat.add_le_add hl (card_image_le.trans hk)).trans (le_of_eq (Nat.add_assoc ..)))

theorem local_zone (G : SimpleGraph (Fin N)) (k i : ℕ) (S : Finset (Fin N))
    (h : ∀ a ∈ S, ∀ v, Near G i a v → G.degree v ≤ k) :
    (zone G i S).card ≤ (k+2)^i * S.card := by
  induction i with
  | zero =>
    have he : zone G 0 S = S := by ext j;simp [zone,Near]
    simp [he]
  | succ i ih =>
    let A := zone G i S
    have hh : A.card ≤ (k+2)^i * S.card := ih (fun a ha v hv => h a ha v hv.incr)
    have hs : zone G (i+1) S ⊆ A ∪ A.biUnion (fun v => G.neighborFinset v) := by
      intro y hy
      obtain ⟨x,hx,hxy⟩ := in_zone.mp hy
      rw [Near] at hxy
      rcases hxy with he|⟨c,hc,he⟩
      · exact mem_union_left _ (in_zone.mpr ⟨x,hx,he⟩)
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨c,in_zone.mpr ⟨x,hx,hc⟩,(G.mem_neighborFinset _ _).mpr he⟩)
    have hc : (A.biUnion (fun v => G.neighborFinset v)).card ≤ A.card*k := by
      apply card_biUnion_le.trans
      refine le_trans (sum_le_sum (g:=fun _ => k) ?_) (by simp)
      intro v hv
      obtain ⟨a,ha,he⟩ := in_zone.mp hv
      exact h a ha v he.incr
    rw [pow_succ',mul_assoc]
    exact ((card_le_card hs).trans (card_union_le _ _)).trans
      ((show A.card+_ ≤ (k+2)*A.card by nlinarith only [hc,Nat.zero_le A.card]).trans
        (Nat.mul_le_mul_left _ hh))

/-- W is the union of the subtrees made available for the matching.
Only vertices of degree greater than k need the boundary condition. -/
structure Region (G : SimpleGraph (Fin N)) (z : Fin N) (W : Finset (Fin N)) (L k : ℕ) : Prop where
  small : Small G W L
  away : ∀ i ∈ W, ¬ Near G 3 z i
  boundary : ∀ v, v ∉ W → k < G.degree v → ∃ a, ∀ i ∈ W, G.Adj v i → i = a

def cap (k b : ℕ) := 3*((k+2)^3*b)

structure Control (Λ : Layout G z k r b b N t) : Prop where
  loss : Λ.cut.C.card - Λ.forest.A.card ≤ cap k b
  border : ∀ v ∈ Λ.cut.C, v ∉ Λ.forest.A → k < G.degree v →
    ∃ a, ∀ i ∈ Λ.forest.A, G.Adj v i → i = a

end RandomTree.Shapes
