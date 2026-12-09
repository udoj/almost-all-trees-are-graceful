import Graceful.Tests

/-! First choose the colours, then round in the resulting hypergraph. -/
noncomputable section
namespace RandomTree.Restricted
open Finset Colour Rounding Real
open scoped Classical
variable {V E A J : Type} [DecidableEq V] [DecidableEq A] [Fintype V]
  [Fintype E] [Fintype A] [Fintype J]
  {s : E → Finset V} {a : E → V → A} {x w : E → ℝ} {P : V → Law A}
  {C : J → E → ℝ} {N k B L D δ : ℝ} {y : V → A}

structure Slack (s : E → Finset V) (a : E → V → A) (x : E → ℝ) (P : V → Law A)
    (N k B L δ : ℝ) : Prop where
  scale : 1 ≤ N
  size : (Fintype.card V:ℝ) ≤ N
  rank_pos : 1 ≤ k
  pair_pos : 0 < B
  margin : 0 < δ
  nonempty : ∀ e, (s e).Nonempty
  rank : ∀ e, ((s e).card:ℝ) ≤ k
  nn : ∀ e, 0 ≤ x e
  cap : ∀ i, load s x i ≤ L
  pair : ∀ i j, i ≠ j → link s x i j ≤ B/N
  untested : ∀ i b, forecast P (testAt s a x i b) ≤ 1-δ

def Succeeds (s : E → Finset V) (a : E → V → A) (w : E → ℝ)
    (C : J → E → ℝ) (N δ : ℝ) (y : V → A) :=
  ∃ M : Finset E, Matching s M ∧ (∀ e ∈ M, Accepts s a y e) ∧ ∀ j,
    |(∑ e ∈ M, C j e) - ∑ e, w e*C j e| ≤ 2*δ*N

omit [Fintype J] in
theorem Slack.exposures (h : Slack s a x P N k B L δ) (hd : 0 < D) (hb : L*D ≤ B)
    (hc : ∀ j e, C j e ∈ Set.Icc (0:ℝ) D) :
    ∀ u i, exposure (tests s a x N C u) i ≤ B/N := by
  have hn : 0 < N := zero_lt_one.trans_le h.scale
  rintro (⟨i,b⟩|j) v
  · exact testAt_exposure h.nn (div_nonneg h.pair_pos.le hn.le) h.pair a i b v
  exact (testGoal_exposure h.nn hn hd.le h.cap a (hc j) v).trans
    (div_le_div_of_nonneg_right hb hn.le)

omit [Fintype J] in
theorem Slack.packing (h : Slack s a x P N k B L δ)
    (hy : Accurate P (tests s a x N C) (fun _ => δ) y) :
    Packing s (keep s a x y) N k B := by
  have hle (e : E) : keep s a x y e ≤ x e := by
    unfold keep; split
    · exact le_rfl
    exact h.nn _
  refine ⟨h.scale,h.size,h.rank_pos,h.pair_pos.le,h.nonempty,h.rank,?_,?_,?_⟩
  · intro e
    unfold keep;split
    · exact h.nn _
    exact le_rfl
  · intro i
    have hh : |Colour.score (testAt s a x i (y i)) y - forecast P (testAt s a x i (y i))| < δ :=
      hy (.inl (i,y i))
    rw [testAt_score] at hh
    linarith only [(abs_lt.mp hh).2,h.untested i (y i)]
  intro i j hn
  refine le_trans ?_ (h.pair i j hn)
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hle e) (inc_nn _ _ _)) (inc_nn _ _ _)

omit [Fintype J] in
theorem objectives (hn : 0 < N) (hy : Accurate P (tests s a x N C) (fun _ => δ) y) (j : J) :
    |(∑ e, keep s a x y e * C j e) - ∑ e, nominal s a x P e * C j e| ≤ δ*N := by
  have hh : |Colour.score (testGoal s a x N (C j)) y - forecast P (testGoal s a x N (C j))| < δ :=
    hy (.inr j)
  rw [testGoal_score,testGoal_forecast,← sub_div,abs_div,abs_of_pos hn,div_lt_iff₀ hn] at hh
  exact hh.le

variable [DecidableEq E]

theorem Slack.success (h : Slack s a x P N k B L δ) (hd : 0 < D)
    (hc : ∀ j e, C j e ∈ Set.Icc (0:ℝ) D)
    (hn : threshold (Fintype.card J) k B D δ ≤ N)
    (hy : Accurate P (tests s a x N C) (fun _ => δ) y) :
    Succeeds s a (nominal s a x P) C N δ y := by
  let R := fun j e => if Accepts s a y e then C j e else 0
  have hr (j : J) (e : E) : R j e ∈ Set.Icc (0:ℝ) D := by
    unfold R;split
    · exact hc _ _
    exact ⟨le_rfl,hd.le⟩
  obtain ⟨M,hm,hu⟩ := Rounding.round (h.packing hy) hd h.margin hr hn
  refine ⟨M.filter (Accepts s a y),?_,fun _ hh => (mem_filter.mp hh).2,?_⟩
  · exact fun e he f hf hne => hm e (mem_filter.mp he).1 f (mem_filter.mp hf).1 hne
  intro j
  have he : (∑ e, keep s a x y e * R j e) = ∑ e, keep s a x y e * C j e := by
    apply sum_congr rfl
    intro e _
    unfold R keep
    split <;> simp
  have h1 := hu j
  rw [he] at h1
  rw [sum_filter,two_mul,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h1
    (objectives (zero_lt_one.trans_le h.scale) hy j))

theorem coloured_rounding (h : Slack s a x P N k B L δ) (hd : 0 < D) (hb : L*D ≤ B)
    (hc : ∀ j e, C j e ∈ Set.Icc (0:ℝ) D)
    (hn : threshold (Fintype.card J) k B D δ ≤ N) :
    prob (product P) (fun y => ¬ Succeeds s a (nominal s a x P) C N δ y) ≤
      ((Fintype.card V:ℝ)*Fintype.card A + Fintype.card J)*2*
        exp (-(δ^2)*N/(2*B^2)) := by
  have hh := failure_tests P _ (zero_lt_one.trans_le h.scale) h.size h.pair_pos
    (h.exposures hd hb hc) h.margin
  rw [Fintype.card_sum,Fintype.card_prod,Nat.cast_add,Nat.cast_mul] at hh
  refine le_trans ?_ hh
  unfold prob
  apply mono
  intro y
  split
  next hy => rw [if_pos (mt (h.success hd hc hn) hy)]
  split <;> norm_num

end RandomTree.Restricted
