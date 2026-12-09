import Graceful.Rates

/-! The negative sum of squares in the vertex estimate pays for the error
in all of the global objectives. -/
noncomputable section
namespace RandomTree.Rounding
open Finset Real
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] {s : E → Finset V}
  {x w : E → ℝ} {N k L q Q t : ℝ} {M : Finset E}

def waste (s : E → Finset V) (x : E → ℝ) :=
  ∑ e, x e * (residual s x e)^2

def linearPart (s : E → Finset V) (x c : E → ℝ) (a d : ℝ) :=
  2*d*(∑ e, x e * (-a * c e * residual s x e))

def variancePart (s : E → Finset V) (x c : E → ℝ) (a : ℝ) :=
  ∑ e, x e * (charge s x c a e)^2

def vertexEnergy (s : E → Finset V) (w : E → ℝ) : Value E :=
  fun M t => ∑ v, (dev s w v M t)^2

def vertexErr (k L Q : ℝ) := L*(2*k*(k*(k*Q))) + k*Q*(L*(k*L))

theorem collect (s : E → Finset V) (x : E → ℝ) (d : V → ℝ) :
    (∑ v, linearPart s x (inc s v) 1 (d v)) =
      ∑ e, x e * (-2 * residual s x e * ∑ v ∈ s e, d v) := by
  conv_lhs => simp only [linearPart,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_inc s e d,mul_sum,mul_sum]
  apply sum_congr rfl
  intro v _
  ring

theorem Bounds.negative_square (h : Bounds s x N k L q)
    {d : V → ℝ} (hd : Tracks s x d) :
    (∑ v, linearPart s x (inc s v) 1 (d v)) + waste s x ≤
      N*L*(2*k*(k*(k*q))) := by
  rw [collect,waste,← sum_add_distrib]
  have hk := h.rank_nn
  have hq := h.pair_nn
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.mass (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro e _
  by_cases he : x e = 0
  · simp [he]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h.nn e)
  obtain ⟨ha,hb⟩ := h.skew hd e he
  have hr : -residual s x e ≤ k := by
    unfold residual
    linarith only [amount_nn s h.nn (s e),h.rank e]
  linarith only [mul_le_mul_of_nonneg_right hr ha, mul_le_mul_of_nonneg_left hb hk,
    sq_nonneg (residual s x e)]

theorem Bounds.v_variance (h : Bounds s x N k L q) (hn : (Fintype.card V:ℝ) ≤ N)
    {d : V → ℝ} (hd : Tracks s x d) :
    (∑ v, variancePart s x (inc s v) 1) ≤
      L*(∑ v, d v ^ 2) + N*(k*q*(L*(k*L))) := by
  have hl := sum_le_sum (s:=univ) (fun v _ => h.local_sq hd v)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hl
  have hk := h.rank_nn
  have hq := h.pair_nn
  have hL := h.cap_nn
  exact hl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (by positivity)))

variable [DecidableEq E]

theorem vertex_drift (h : Bounds s (weight s w M t) N k L (Q/N))
    (hn : (Fintype.card V:ℝ) ≤ N) :
    Drift (weight s w M t) M t (vertexEnergy s w)
      (L * vertexEnergy s w M t - waste s (weight s w M t) + vertexErr k L Q) := by
  let x := weight s w M t
  let d := fun v => dev s w v M t
  let a := fun v => linearPart s x (inc s v) 1 (d v)
  let b := fun v => variancePart s x (inc s v) 1
  have hu (v : V) : Drift x M t (fun R u => dev s w v R u ^ 2) (a v + b v) :=
    discrepancy_drift h.nonempty w (inc s v) M 1 (a:=fun _ => 1)
      (show HasDerivAt (fun _ : ℝ => (1:ℝ)) (1-1) t by rw [sub_self];exact hasDerivAt_const _ _)
  refine (drift_sum hu).mono ?_
  rw [sum_add_distrib]
  have ht : Tracks s x d := tracks_dev s w M t
  have h1 := h.negative_square ht
  have h2 := h.v_variance hn ht
  have h3 : N*L*(2*k*(k*(k*(Q/N)))) + N*(k*(Q/N)*(L*(k*L))) = vertexErr k L Q := by
    have hn' : 0 < N := zero_lt_one.trans_le h.scale
    unfold vertexErr
    field_simp
    ring
  change (∑ v, linearPart s x (inc s v) 1 (d v)) + (∑ v, variancePart s x (inc s v) 1)
    ≤ L * (∑ v, d v ^ 2) - waste s x + vertexErr k L Q
  change (∑ v, linearPart s x (inc s v) 1 (d v)) + waste s x ≤ _ at h1
  change (∑ v, variancePart s x (inc s v) 1) ≤ _ at h2
  linarith only [h1,h2,h3]

end RandomTree.Rounding
