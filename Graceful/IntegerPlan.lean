import Graceful.DepthEdits

/-! Section 2 data on the full interval. The parameter K here is the
difference cutoff and has no connection with the degree cutoff. -/
noncomputable section
namespace RandomTree.Placement
open Finset Function Slot Fractional Colour
open scoped Classical
variable {N K : ℕ} {q ε ξ β : ℝ} {V : Finset (Slot N)} {u v : Triple N → ℝ}

def largeDiff (N : ℕ) : Slot N → Prop
  | diff d => 9*(N-1) < 10*d
  | _ => False

structure IntegerPlan (N K : ℕ) (ε ξ : ℝ) (V : Finset (Slot N)) (u v : Triple N → ℝ) : Prop where
  hn : 2 ≤ N
  hk : 1 ≤ K
  hx : 0 < ξ
  cut : ξ*((N:ℝ)-1) ≤ K
  marg : Marginals V (u+v) ((N:ℝ)-1) ε
  top : ∀ i ∈ V, largeDiff N i → 2*base ε-100*ε^2 ≤ raw (u+v) i
  lower : ∀ z, Injective (index z) → slots z ⊆ V →
    ε*((N:ℝ)-1)/(2*((N:ℝ)-1+1)^3) ≤ (u+v) z
  activeU : Tame K u
  activeV : Tame K v
  flat : ∀ z, |u z| ≤ ε/(2*((N:ℝ)-1)^2)
  localPart : Localized K 1 ε v

def pathCap (q ε ξ : ℝ) := ε/(2*q^4) + 20/(q^4*ε^9*ξ^2)

theorem pathCap_pos (hq : 0 < q) (he : 0 < ε) (hx : 0 < ξ) : 0 < pathCap q ε ξ := by
  unfold pathCap
  positivity

variable (a : IntegerPlan N K ε ξ V u v)
include a
theorem IntegerPlan.adjust (hq : 0 < q) (z : Triple N) (w : Triple N → ℝ) :
    |adjusted q (scaleW ε) w z| ≤ |w z|/q^4 := by
  have hb := zero_lt_one.trans_le a.marg.scale.1
  unfold adjusted
  rw [abs_div,abs_of_pos (show 0 < (2*q)^4*scaleW ε by positivity)]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ (2*q)^4) a.marg.scale.1)
  exact pow_le_pow_left₀ hq.le (by linarith) _

theorem IntegerPlan.flat_bound (hq : 0 < q) (z : Triple N) :
    |adjusted q (scaleW ε) u z| ≤ ε/(2*q^4*((N:ℝ)-1)^2) := by
  refine (a.adjust hq z u).trans ((div_le_div_of_nonneg_right (a.flat z) (by positivity)).trans ?_)
  rw [← div_mul_eq_div_div]
  exact le_of_eq (by ring)

theorem IntegerPlan.depth_bound (hq : 0 < q) :
    Localized K q ε (adjusted q (scaleW ε) v) := by
  intro z hz
  obtain ⟨k,hk,hc,hd⟩ := a.localPart z (fun h => hz (by simp [adjusted,h]))
  refine ⟨k,hk,(a.adjust hq z v).trans
    ((div_le_div_of_nonneg_right hc (by positivity)).trans ?_),hd⟩
  rw [← div_mul_eq_div_div]
  exact le_of_eq (by ring)

omit a in
theorem adjusted_add (q : ℝ) (u v : Triple N → ℝ) (ε : ℝ) : adjusted q (scaleW ε) (u+v) =
    adjusted q (scaleW ε) u + adjusted q (scaleW ε) v := by
  funext z
  simp only [adjusted,Pi.add_apply,add_div]

theorem IntegerPlan.bound (hq : 0 < q) (z : Triple N) :
    |adjusted q (scaleW ε) (u+v) z| ≤ pathCap q ε ξ/((N:ℝ)-1)^2 := by
  have hm := a.marg.hm
  have he := a.marg.he
  have hx := a.hx
  rw [adjusted_add,Pi.add_apply,pathCap,add_div]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [← div_mul_eq_div_div]
    exact a.flat_bound hq z
  by_cases hz : adjusted q (scaleW ε) v z = 0
  · rw [hz,abs_zero];positivity
  obtain ⟨k,hk,hc,_⟩ := a.depth_bound hq z hz
  refine hc.trans ?_
  rw [← div_mul_eq_div_div]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have hu := a.cut.trans (Nat.cast_le.mpr hk)
  rw [mul_assoc (q^4*ε^9),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) (by positivity)

theorem IntegerPlan.edits (hq : 0 < q) {D : Finset (Draw N)}
    (hs : SparseEdits K (tolerance q ε) D) (r : Role) (i : Draw N) :
    impact (adjusted q (scaleW ε) (u+v)) r i D ≤ ε^2/5 := by
  rw [adjusted_add]
  exact sparse_impact a.hn a.hk a.marg.he (a.marg.tiny.trans (by norm_num)) hq hs
    (fun z hz => a.activeU z (fun h => hz (by simp [adjusted,h]))) (a.flat_bound hq)
    (fun z hz => a.activeV z (fun h => hz (by simp [adjusted,h]))) (a.depth_bound hq) r i

end RandomTree.Placement
