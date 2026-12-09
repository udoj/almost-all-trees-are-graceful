import Graceful.BoxRoles

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
variable {G : SimpleGraph (V m)} {S : Finset (V m)} {u v : Role m}
    {P : V m → Law (V m)} {a : ℝ}

theorem mark_sum {I : Type} (A : Finset I) (f : I → ℝ) (h : ∀ i ∈ A, 0 ≤ f i)
    (h' : ∃ i ∈ A, 1 ≤ f i) : 1 ≤ ∑ i ∈ A, f i := by
  obtain ⟨i,hi,hf⟩ := h'
  exact hf.trans (single_le_sum h hi)

theorem expect_sum {X I : Type} [Fintype X] (p : Law X) (s : Finset I) (f : I → X → ℝ) :
    mean p (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean p (f i) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

theorem at_one (p : Law (V m)) (ha : 0 ≤ a) (h : ∀ i, p.mass i ≤ a)
    (z : ℤ) : mean p (fun x => mark ((x.val:ℤ) = z)) ≤ a := by
  by_cases hv : ∃ y : V m, (y.val:ℤ) = z
  · obtain ⟨y,rfl⟩ := hv
    simpa [mean,mark,mul_ite,Fin.val_inj] using h y
  push_neg at hv
  simpa [mean,mark,hv] using ha

structure Spread (P : V m → Law (V m)) (a : ℝ) : Prop where
  positive : 0 ≤ a
  small : ∀ i x, (P i).mass x ≤ a

theorem Spread.dist (h : Spread P a) (i y : V m) (d : ℕ) :
    mean (P i) (fun x => mark (distLabel x y = d)) ≤ 2*a := by
  have hh := add_le_add (at_one (P i) h.positive (h.small i) (y.val+d))
    (at_one (P i) h.positive (h.small i) (y.val-d))
  rw [two_mul]
  apply le_trans _ hh
  rw [← Colour.add]
  apply Colour.mono
  intro x
  unfold distLabel mark
  split_ifs <;> norm_num; omega

theorem Spread.local_atom (h : Spread P a) (hu : u ∈ slotsOf G S)
    {i : V m} (hi : i ∈ deps u) (f : Map m) (d : ℕ) :
    mean (P i) (fun x => mark (num (update f i x) u = d)) ≤ 2*a := by
  rcases u with b|e
  · simp [deps] at hi
    subst b
    simp only [num,Sum.elim_inl,update_self]
    simpa using (at_one (P i) h.positive (h.small i) d).trans
      (show a ≤ 2*a by linarith [h.positive])
  induction e using Sym2.inductionOn with
  | _ b c =>
    have hbc := (edge_ends hu).2.2.ne
    simp [deps,Sym2.mem_iff] at hi
    change mean _ (fun x => mark (distLabel (update f i x b) (update f i x c) = d)) ≤ _
    rcases hi with rfl|rfl
    · simp only [update_self,update_of_ne (Ne.symm hbc)]; exact h.dist i _ _
    have hs (x y : V m) : distLabel x y = distLabel y x := by unfold distLabel;omega
    simp only [update_self,update_of_ne hbc,hs (f b)]
    exact h.dist i _ _

theorem Spread.atom (h : Spread P a) (hu : u ∈ slotsOf G S) (d : ℕ) :
    mean (product P) (fun f => mark (num f u = d)) ≤ 2*a := by
  obtain ⟨i,hi⟩ := deps_nonempty u
  rw [← resample P i]
  exact (Colour.mono _ (fun f => h.local_atom hu hi f d)).trans_eq (constant _ _)

theorem separate_deps (hu : u ∈ slotsOf G S) (hv : v ∈ slotsOf G S) (hne : u ≠ v) :
    (∃ i ∈ deps u, i ∉ deps v) ∨ (∃ i ∈ deps v, i ∉ deps u) := by
  by_contra! nh
  exact hne (deps_inj hu hv (Subset.antisymm (fun _ => nh.1 _) (fun _ => nh.2 _)))

theorem Spread.joint_aux (h : Spread P a) (hu : u ∈ slotsOf G S) (hv : v ∈ slotsOf G S)
    {i : V m} (hi : i ∈ deps u) (hi' : i ∉ deps v) (c d : ℕ) :
    mean (product P) (fun f => mark (num f u = c ∧ num f v = d)) ≤ (2*a)^2 := by
  rw [← resample P i, sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.atom hv d) (by have := h.positive; positivity : 0 ≤ 2*a))
  rw [← Colour.mul]
  apply Colour.mono
  intro f
  simp only [unchanged f hi']
  by_cases h' : num f v = d
  · simp only [h',and_true,show mark True = 1 from if_pos trivial,mul_one]; exact h.local_atom hu hi f c
  simp [h',mark,constant]

theorem Spread.joint (h : Spread P a) (hu : u ∈ slotsOf G S) (hv : v ∈ slotsOf G S)
    (hne : u ≠ v) (c d : ℕ) :
    mean (product P) (fun f => mark (num f u = c ∧ num f v = d)) ≤ (2*a)^2 := by
  rcases separate_deps hu hv hne with ⟨_,hi,hj⟩|⟨_,hi,hj⟩
  · exact h.joint_aux hu hv hi hj c d
  simpa only [and_comm] using h.joint_aux hv hu hi hj d c

theorem Spread.collision (h : Spread P a) (hu : u ∈ slotsOf G S) (hv : v ∈ slotsOf G S)
    (hne : u ≠ v) :
    mean (product P) (fun f => mark (num f u = num f v)) ≤ 2*a := by
  have aux {u v : Role m} (ha : u ∈ slotsOf G S) {i : V m} (hi : i ∈ deps u)
      (hj : i ∉ deps v) : mean (product P) (fun f => mark (num f u = num f v)) ≤ 2*a := by
    rw [← resample P i]
    simp only [unchanged _ hj]
    exact (Colour.mono _ (fun f => h.local_atom ha hi f (num f v))).trans_eq (constant _ _)
  rcases separate_deps hu hv hne with ⟨_,hi,hj⟩|⟨_,hi,hj⟩
  · exact aux hu hi hj
  simpa only [eq_comm] using aux hv hi hj

end RandomTree.Supply.Box
