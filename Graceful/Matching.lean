import Graceful.Potential
import Mathlib.Data.Fintype.Sum

/-! A singleton of weight equal to the unused capacity of each vertex
makes the fractional matching saturated without changing any pair load. -/
noncomputable section
namespace RandomTree.Rounding
open Finset Real
open scoped Classical
variable {V E J : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype J]
  {s : E → Finset V} {w : E → ℝ} {C : J → E → ℝ} {N k T B : ℝ}

structure Packing (s : E → Finset V) (w : E → ℝ) (N k B : ℝ) : Prop where
  scale : 1 ≤ N
  size : (Fintype.card V:ℝ) ≤ N
  rank_pos : 1 ≤ k
  pair_nn : 0 ≤ B
  nonempty : ∀ e, (s e).Nonempty
  rank : ∀ e, ((s e).card : ℝ) ≤ k
  nn : ∀ e, 0 ≤ w e
  cap : ∀ v, load s w v ≤ 1
  pair : ∀ u v, u ≠ v → link s w u v ≤ B/N

def augmented (s : E → Finset V) : E ⊕ V → Finset V := Sum.elim s (fun v => {v})
def padded (s : E → Finset V) (w : E → ℝ) : E ⊕ V → ℝ :=
  Sum.elim w (fun v => 1 - load s w v)

theorem augmented_load (s : E → Finset V) (w : E → ℝ) (v : V) :
    load (augmented s) (padded s w) v = 1 := by
  rw [load,Fintype.sum_sum_type]
  change load s w v + (∑ u, (1 - load s w u) * inc (augmented s) v (.inr u)) = 1
  simp [inc,augmented]

theorem augmented_pair (s : E → Finset V) (w : E → ℝ) {u v : V} (hu : u ≠ v) :
    link (augmented s) (padded s w) u v = link s w u v := by
  rw [link,load,Fintype.sum_sum_type]
  refine (congrArg (fun r => link s w u v + r) ?_).trans (add_zero _)
  apply sum_eq_zero
  intro i _
  by_cases hi : u = i
  · subst i
    simp [inc,augmented,Ne.symm hu]
  simp [inc,augmented,hi]

theorem Packing.saturate (h : Packing s w N k B) :
    Bounds (augmented s) (padded s w) N k 1 (B/N) := by
  have hn := lt_of_lt_of_le zero_lt_one h.scale
  have hs (e : E ⊕ V) : (augmented s e).Nonempty := by
    cases e with
    | inl e => exact h.nonempty e
    | inr v => exact singleton_nonempty v
  have hx (e : E ⊕ V) : 0 ≤ padded s w e := by
    cases e with
    | inl e => exact h.nn e
    | inr v => exact sub_nonneg.mpr (h.cap v)
  have hl (v : V) := (augmented_load s w v).le
  refine ⟨h.scale,zero_le_one.trans h.rank_pos,zero_le_one,
    div_nonneg h.pair_nn hn.le,?_,hs,hx,hl,?_,mass_le h.size hs hx hl zero_le_one⟩
  · intro e
    cases e with
    | inl e => exact h.rank e
    | inr v => simpa [augmented] using h.rank_pos
  intro u v huv
  rw [augmented_pair s w huv]
  exact h.pair _ _ huv

variable [DecidableEq E]

def realEdges (M : Finset (E ⊕ V)) := univ.filter fun e => Sum.inl e ∈ M

omit [Fintype V] in
theorem real_matching {M : Finset (E ⊕ V)} (h : Matching (augmented s) M) :
    Matching s (realEdges M) := by
  intro e he f hf hn
  exact h (.inl e) (mem_filter.mp he).2 (.inl f) (mem_filter.mp hf).2 (fun he => hn (Sum.inl.inj he))

theorem real_score (M : Finset (E ⊕ V)) (c : E → ℝ) :
    ∑ e ∈ M, Sum.elim c (fun _ => 0) e = ∑ e ∈ realEdges M, c e := by
  have he : (∑ e ∈ M, Sum.elim c (fun _ => 0) e) =
      ∑ e, if e ∈ M then Sum.elim c (fun _ => 0) e else 0 := by
    rw [sum_ite_mem,univ_inter]
  rw [he,Fintype.sum_sum_type,realEdges,sum_filter]
  simp

/-- Simultaneous rounding with a finite error bound, valid also for repeated
edges and objectives that vanish on some of the edges. -/
theorem simultaneous (h : Packing s w N k B) (hT : 0 ≤ T)
    (hc : ∀ j e, C j e ∈ Set.Icc (0:ℝ) 1) :
    ∃ M : Finset E, Matching s M ∧ ∀ j,
      ((∑ e ∈ M, C j e) - target T 0 * (∑ e, w e*C j e))^2 ≤
        N * factor (Fintype.card J) k B T := by
  let A : J → E ⊕ V → ℝ := fun j => Sum.elim (C j) (fun _ => 0)
  have ha (j : J) (e : E ⊕ V) : A j e ∈ Set.Icc (0:ℝ) 1 := by
    cases e with
    | inl e => exact hc j e
    | inr v => exact ⟨le_rfl,zero_le_one⟩
  obtain ⟨M,hm,hu⟩ := saturated h.saturate h.size (augmented_load s w) h.pair_nn hT ha
  refine ⟨realEdges M,real_matching hm,?_⟩
  intro j
  have he : (∑ e, padded s w e * A j e) = ∑ e, w e * C j e := by
    rw [Fintype.sum_sum_type]
    simp [padded,A]
  have hh := hu j
  rw [he,show (∑ e ∈ M, A j e) = ∑ e ∈ realEdges M, C j e from real_score M (C j)] at hh
  exact hh

end RandomTree.Rounding
