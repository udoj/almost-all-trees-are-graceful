import Graceful.Evolution

noncomputable section
namespace RandomTree.Rounding
open Finset Real
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype E] {s : E → Finset V} {w x : E → ℝ}
  {N k L q T B t : ℝ} {M : Finset E}

structure Bounds (s : E → Finset V) (x : E → ℝ) (N k L q : ℝ) : Prop where
  scale : 1 ≤ N
  rank_nn : 0 ≤ k
  cap_nn : 0 ≤ L
  pair_nn : 0 ≤ q
  rank : ∀ e, ((s e).card : ℝ) ≤ k
  nonempty : ∀ e, (s e).Nonempty
  nn : ∀ e, 0 ≤ x e
  cap : ∀ v, load s x v ≤ L
  pair : ∀ u v, u ≠ v → link s x u v ≤ q
  mass : (∑ e, x e) ≤ N * L

theorem Bounds.span (h : Bounds s x N k L q) (e : E) : amount s x (s e) ≤ k*L :=
  amount_le h.nn h.cap h.cap_nn (h.rank e)

omit [Fintype E] [DecidableEq V] in
theorem weight_nonneg (s : E → Finset V) (hw : ∀ e, 0 ≤ w e)
    (M : Finset E) (t : ℝ) (e : E) : 0 ≤ weight s w M t e := by
  unfold weight
  split
  · exact mul_nonneg (hw e) (exp_pos _).le
  exact le_rfl

omit [Fintype E] [DecidableEq V] in
theorem weight_le {f : E} (h : ((s f).card:ℝ) ≤ k) (hk : 0 ≤ k) (hw : 0 ≤ w f)
    (ht : t ∈ Set.Icc (0:ℝ) T) (M : Finset E) :
    weight s w M t f ≤ exp (k*T)*w f := by
  unfold weight
  split
  · rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hw
    exact exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (by linarith : ((s f).card:ℝ)-1 ≤ k)
      ht.1).trans (mul_le_mul_of_nonneg_left ht.2 hk))
  exact mul_nonneg (exp_pos _).le hw

theorem load_dom {a : ℝ} (s : E → Finset V) (hx : ∀ e, x e ≤ a*w e) (v : V) :
    load s x v ≤ a * load s w v := by
  rw [load,load,mul_sum]
  apply sum_le_sum
  intro e _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hx e) (inc_nn _ _ _)

theorem Bounds.at_time (h : Bounds s w N k 1 (B/N)) (hb : 0 ≤ B)
    (ht : t ∈ Set.Icc (0:ℝ) T) (M : Finset E) :
    Bounds s (weight s w M t) N k (exp (k*T)) (exp (k*T)*B/N) := by
  have hn : 0 < N := lt_of_lt_of_le zero_lt_one h.scale
  have hh (e : E) := weight_le (h.rank e) h.rank_nn (h.nn e) ht M
  refine ⟨h.scale,h.rank_nn,(exp_pos _).le,by positivity,h.rank,h.nonempty,
    weight_nonneg s h.nn M t,?_,?_,?_⟩
  · intro v
    exact (load_dom s hh v).trans (mul_le_of_le_one_right (exp_pos _).le (h.cap v))
  · intro u v huv
    have hl (e : E) : weight s w M t e * inc s u e ≤ exp (k*T)*(w e * inc s u e) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hh e) (inc_nn _ _ _)
    rw [mul_div_assoc]
    exact (load_dom s hl v).trans (mul_le_mul_of_nonneg_left (h.pair _ _ huv) (exp_pos _).le)
  refine (sum_le_sum (s:=univ) (fun e _ => hh e)).trans ?_
  rw [← mul_sum,mul_comm N]
  exact mul_le_mul_of_nonneg_left (by simpa using h.mass) (exp_pos _).le

def dev (s : E → Finset V) (w : E → ℝ) (v : V) :=
  discrepancy s w (inc s v) (fun _ => 1) 1

def Tracks (s : E → Finset V) (x : E → ℝ) (d : V → ℝ) :=
  ∀ e, x e ≠ 0 → ∀ v ∈ s e, d v = load s x v - 1

theorem tracks_dev (s : E → Finset V) (w : E → ℝ) (M : Finset E) (t : ℝ) :
    Tracks s (weight s w M t) (fun v => dev s w v M t) := by
  intro e he v hv
  have hu : (∑ f ∈ M, inc s v f) = 0 := by
    apply sum_eq_zero
    intro f hf
    have hh : v ∉ s f := fun h => disjoint_left.mp (active_of_ne he f hf) hv h
    exact if_neg hh
  simp only [dev,discrepancy,hu,zero_add,one_mul,load]

theorem Bounds.skew (h : Bounds s x N k L q) {d : V → ℝ}
    (hd : Tracks s x d) (e : E) (he : x e ≠ 0) :
    0 ≤ (∑ v ∈ s e, d v) - residual s x e ∧
    (∑ v ∈ s e, d v) - residual s x e ≤ k * (k*q) := by
  rw [sum_congr rfl (hd e he),sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,residual,
    sub_sub_sub_cancel_right]
  exact ⟨sub_nonneg.mpr (union_le s h.nn _),(overlap_le h.nn h.pair_nn h.pair (h.rank e)).trans
    (mul_le_mul_of_nonneg_right (h.rank e) (mul_nonneg h.rank_nn h.pair_nn))⟩

theorem Bounds.loss (h : Bounds s x N k L q) (v : V) :
    (∑ e, x e * lost s x v (s e)) ≤ L*(k*L) := by
  change (∑ e, x e * removal s x (inc s v) e) ≤ _
  rw [removal_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.cap v) (mul_nonneg h.rank_nn h.cap_nn))
  rw [load,sum_mul]
  exact sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (h.span e) (mul_nonneg (h.nn e) (inc_nn _ _ _))

theorem Bounds.local_sq (h : Bounds s x N k L q) {d : V → ℝ}
    (hd : Tracks s x d) (v : V) :
    (∑ e, x e * (charge s x (inc s v) 1 e)^2) ≤
      L*(d v)^2 + k*q*(L*(k*L)) := by
  have hp : 0 ≤ k*q := mul_nonneg h.rank_nn h.pair_nn
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (h.cap v) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (h.loss v) hp))
  rw [load,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases he : x e = 0
  · simp [he]
  rw [mul_assoc, mul_left_comm (k*q), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h.nn e)
  rw [charge,one_mul]
  change (inc s v e - lost s x v (s e))^2 ≤ _
  have hn := lost_nn s h.nn v (s e)
  by_cases hv : v ∈ s e
  · rw [inc,if_pos hv,one_mul,hd e he v hv]
    have hh : (1 - lost s x v (s e))^2 = (load s x v - 1)^2 := by
      rw [lost_mem s x hv]; ring
    rw [hh]
    exact le_add_of_nonneg_right (mul_nonneg hp hn)
  rw [inc,if_neg hv,zero_mul,zero_add,zero_sub,neg_sq,sq]
  exact mul_le_mul_of_nonneg_right (lost_le h.nn h.pair_nn h.pair hv (h.rank e)) hn

end RandomTree.Rounding
