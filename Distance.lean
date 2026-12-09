import Repairs

noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Filter
open scoped Classical Topology
variable {n : ℕ} {G S : SimpleGraph (Fin n)} {x y : Fin n}

def ends (R : Finset (Sym2 (Fin n))) (v : Fin n) := (R.filter fun e => v ∈ e).card

theorem ends_le (R : Finset (Sym2 (Fin n))) : (∑ v, ends R v) ≤ 2 * R.card := by
  simp only [ends,card_filter]
  rw [sum_comm]
  have h (e : Sym2 (Fin n)) : (∑ v : Fin n, if v ∈ e then 1 else 0) ≤ 2 := by
    rw [← card_filter]
    induction e using Sym2.inductionOn with
    | _ i j =>
      have hh : univ.filter (fun v : Fin n => v ∈ s(i,j)) = {i,j} := by
        ext v; simp [Sym2.mem_iff]
      rw [hh]
      simpa using card_insert_le i ({j} : Finset _)
  exact (sum_le_sum (s:=R) fun i _ => h i).trans_eq (by simp [mul_comm])

theorem excess_bound {k : ℕ} (G : SimpleGraph (Fin n)) (hs : ∀ v, S.degree v ≤ k) :
    (∑ v, (G.degree v - k)) ≤ 2 * (G.edgeFinset \ S.edgeFinset).card := by
  refine le_trans ?_ (ends_le _)
  apply sum_le_sum
  intro i _
  have h : G.incidenceFinset i ⊆ S.incidenceFinset i ∪
      ((G.edgeFinset \ S.edgeFinset).filter fun e => i ∈ e) := by
    simp only [incidenceFinset_eq_filter]
    intro e he
    obtain ⟨hg,hi⟩ := mem_filter.mp he
    by_cases h : e ∈ S.edgeFinset
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hi⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hg,h⟩,hi⟩)
  have hh := (card_le_card h).trans (card_union_le _ _)
  rw [card_incidenceFinset_eq_degree,card_incidenceFinset_eq_degree] at hh
  have := hs i
  unfold ends
  omega

private theorem preserved (hi : ends (S.edgeFinset \ G.edgeFinset) x = 0)
    (ha : S.Adj x y) : G.Adj x y := by
  by_contra! h
  have hh : s(x,y) ∈ (S.edgeFinset \ G.edgeFinset).filter (fun e => x ∈ e) :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_edgeFinset.mpr (S.mem_edgeSet.mpr ha),
      fun he => h (G.mem_edgeSet.mp (mem_edgeFinset.mp he))⟩,by simp⟩
  exact (Nat.ne_of_gt (card_pos.mpr ⟨_,hh⟩)) hi

theorem touches (hs : S.IsTree) (hS : middles S = ∅) (hn : 4 ≤ n)
    (hx : G.degree x = 2) (ha : G.Adj x y) (hy : G.degree y = 1) :
    0 < ends (S.edgeFinset \ G.edgeFinset) x ∨ 0 < ends (S.edgeFinset \ G.edgeFinset) y := by
  by_contra! h
  have h₁ := Nat.eq_zero_of_le_zero h.1
  have h₂ := Nat.eq_zero_of_le_zero h.2
  have unique (j) (hj : S.Adj y j) : j = x := leaf_unique hy (preserved h₂ hj) ha.symm
  have hxy : S.Adj y x := by
    by_contra h'
    apply ha.ne
    refine propagate hs.1 (P:=fun i => i = y) y rfl ?_ x
    rintro i j hij rfl
    exact (h' (unique j hij ▸ hij)).elim
  have dy : S.degree y = 1 := by
    have hu := degree_le_of_closed (S:={x}) (G:=S) (a:=y)
      fun j hj => mem_singleton.mpr (unique j hj)
    rw [card_singleton] at hu
    have hh := (S.degree_pos_iff_exists_adj _).mpr ⟨x,hxy⟩
    omega
  have dd : S.degree x ≤ 2 := by
    rw [← hx,← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    exact card_le_card fun j hj => (G.mem_neighborFinset x j).mpr
      (preserved h₁ ((S.mem_neighborFinset x j).mp hj))
  have dne : S.degree x ≠ 2 := by
    intro h'
    have hm : x ∈ middles S := middle_iff.mpr ⟨h',y,hxy.symm,dy⟩
    simp [hS] at hm
  have hp := (S.degree_pos_iff_exists_adj _).mpr ⟨y,hxy.symm⟩
  have dx : S.degree x = 1 := by omega
  have hh : (univ : Finset (Fin n)) ⊆ {x,y} := by
    intro v _
    refine propagate hs.1 (P:=fun j => j ∈ ({x,y} : Finset _)) x (by simp) ?_ v
    intro i j hij hi
    rcases mem_insert.mp hi with rfl|hi
    · exact mem_insert_of_mem (mem_singleton.mpr (leaf_unique dx hij hxy.symm))
    obtain rfl := mem_singleton.mp hi
    exact mem_insert.mpr (.inl (leaf_unique dy hij hxy))
  have hl := (card_le_card hh).trans (card_insert_le x ({y} : Finset _))
  rw [card_univ,Fintype.card_fin,card_singleton] at hl
  omega

theorem middle_bound (G : SimpleGraph (Fin n)) (hs : S.IsTree) (hS : middles S = ∅)
    (hn : 4 ≤ n) : (middles G).card ≤ 2 * (S.edgeFinset \ G.edgeFinset).card := by
  let R := S.edgeFinset \ G.edgeFinset
  let A := univ.filter (fun v => 0 < ends R v)
  have hc : A.card ≤ 2 * R.card := by
    refine le_trans ?_ (ends_le R)
    unfold A
    rw [card_filter]
    apply sum_le_sum
    intro i _
    split <;> omega
  have pick (i) (hi : i ∈ middles G) : ∃ j, j ∈ A ∧ (j = i ∨ G.Adj i j ∧ G.degree j = 1) := by
    obtain ⟨hd,y,hy,dy⟩ := middle_iff.mp hi
    rcases touches hs hS hn hd hy dy with h|h
    · exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,.inl rfl⟩
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩,.inr ⟨hy,dy⟩⟩
  refine le_trans ?_ hc
  apply card_le_card_of_injective (f:=fun i : ↥(middles G) =>
    (⟨(pick i i.property).choose,(pick i i.property).choose_spec.1⟩ : ↥A))
  intro i j he
  have hi := (pick i i.property).choose_spec.2
  have hj := (pick j j.property).choose_spec.2
  have hh : (pick i i.property).choose = (pick j j.property).choose := congrArg Subtype.val he
  rw [hh] at hi
  have di := (middle_iff.mp i.property).1
  have dj := (middle_iff.mp j.property).1
  apply Subtype.ext
  rcases hi with h|⟨h,d⟩ <;> rcases hj with h'|⟨h',d'⟩
  · exact h.symm.trans h'
  · rw [h] at d';omega
  · rw [h'] at d;omega
  exact leaf_unique d h.symm h'.symm

theorem distance_bounds (ht : G.IsTree) (hn : 4 ≤ n) :
    (∃ S : SimpleGraph (Fin n), S.IsTree ∧ simpleFamily S ∧
      (G.edgeFinset \ S.edgeFinset).card ≤ defect G) ∧
    (∀ S : SimpleGraph (Fin n), S.IsTree → simpleFamily S →
      defect G ≤ 2 * (G.edgeFinset \ S.edgeFinset).card) := by
  refine ⟨nearby ht hn,?_⟩
  intro S hs hf
  rcases hf with h|h
  · exact (min_le_right ..).trans (excess_bound G h)
  have hc : G.edgeFinset.card = S.edgeFinset.card := by
    have h₁ := ht.card_edgeFinset
    have h₂ := hs.card_edgeFinset
    omega
  rw [card_sdiff_comm hc]
  exact (min_le_left ..).trans (middle_bound G hs h hn)

theorem stability (k a : ℕ) (hk : 10 ≤ k) (ha : 1 ≤ a) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.IsTree →
      ¬ AllZeros G → n < D * mass G k ∨
      ∃ S : SimpleGraph (Fin n), S.IsTree ∧ simpleFamily S ∧
        a * (G.edgeFinset \ S.edgeFinset).card < n := by
  obtain ⟨D,hd,h⟩ := obstruction k a hk ha
  refine ⟨D,hd,?_⟩
  filter_upwards [h,eventually_ge_atTop 4] with n hn hn'
  intro G ht hf
  rcases hn G ht hf with hr|hr
  · obtain ⟨S,hs,hp,he⟩ := nearby ht hn'
    have hu : defect G ≤ min (middles G).card (mass G 7) := min_le_min le_rfl (excess_le G)
    exact .inr ⟨S,hs,hp,lt_of_le_of_lt (Nat.mul_le_mul_left a (he.trans hu)) hr⟩
  exact .inl hr

theorem stability_by_edits (k a : ℕ) (hk : 10 ≤ k) (ha : 1 ≤ a) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.IsTree →
      ¬ AllZeros G → ∀ T : SimpleGraph (Fin n), (∀ v, T.degree v ≤ k) →
        L * (G.edgeFinset \ T.edgeFinset).card ≤ n →
      ∃ S : SimpleGraph (Fin n), S.IsTree ∧ simpleFamily S ∧
        a * (G.edgeFinset \ S.edgeFinset).card < n := by
  obtain ⟨D,hd,h⟩ := stability k a hk ha
  refine ⟨D*(k+1)*2,Nat.one_le_iff_ne_zero.mpr (by positivity),?_⟩
  filter_upwards [h] with n hn
  intro G ht hf T hT hh
  refine (hn G ht hf).resolve_left (not_lt.mpr ?_)
  have hm : mass G k ≤ (k+1) * ∑ v, (G.degree v - k) := by
    unfold mass heavy
    rw [sum_filter,mul_sum]
    apply sum_le_sum
    intro v _
    split
    next hv =>
      have h1 : 1 ≤ G.degree v - k := by omega
      have h2 := Nat.mul_le_mul_left k h1
      rw [add_mul,one_mul]
      omega
    exact Nat.zero_le _
  refine (Nat.mul_le_mul_left D (hm.trans (Nat.mul_le_mul_left (k+1)
    (excess_bound G hT)))).trans ?_
  simpa only [mul_assoc] using hh

end RandomTree.Prune
#check RandomTree.Prune.distance_bounds
#print axioms RandomTree.Prune.distance_bounds
#check RandomTree.Prune.stability_by_edits
#print axioms RandomTree.Prune.stability_by_edits
