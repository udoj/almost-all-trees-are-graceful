import Graceful.VertexEnergy

/-! Each objective has its own discrepancy. The remaining fractional mass
is multiplied by a factor which vanishes at the terminal time. -/
noncomputable section
namespace RandomTree.Rounding
open Finset Real
open scoped Classical
variable {V E J : Type} [DecidableEq V] [Fintype E] [Fintype J] {s : E → Finset V}
  {x w c : E → ℝ} {N k L q t T a : ℝ} {M : Finset E}

def goalErr (k L : ℝ) := L*(1+k*L)^2

def target (T t : ℝ) := 1 - exp (t-T)

def goal (s : E → Finset V) (w : E → ℝ) (T : ℝ) (c : E → ℝ) :=
  discrepancy s w c (target T) (target T 0 * ∑ e, w e * c e)

def goalEnergy (s : E → Finset V) (w : E → ℝ) (T : ℝ) (C : J → E → ℝ) : Value E :=
  fun M t => ∑ j, (goal s w T (C j) M t)^2

theorem target_range (h : t ≤ T) : target T t ∈ Set.Icc (0:ℝ) 1 := by
  unfold target
  exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)),sub_le_self _ (exp_pos _).le⟩

theorem target_deriv (T t : ℝ) : HasDerivAt (target T) (target T t - 1) t := by
  convert (((hasDerivAt_id' t).sub_const T).exp.const_sub (1:ℝ)) using 1
  unfold target
  ring

theorem scalar_absorb (hn : 0 < N) (ha : a ∈ Set.Icc (0:ℝ) 1) (d r : ℝ) :
    2*d*(-a*r) ≤ d^2/N + N*r^2 := by
  have h : -2*d*r ≤ d^2/N + N*r^2 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hn]
    linarith only [sq_nonneg (d+N*r)]
  rw [show 2*d*(-a*r) = a*(-2*d*r) by ring]
  exact (mul_le_mul_of_nonneg_left h ha.1).trans (mul_le_of_le_one_left (by positivity) ha.2)

theorem Bounds.goal_linear (h : Bounds s x N k L q)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hc : ∀ e, c e ∈ Set.Icc (0:ℝ) 1) (d : ℝ) :
    linearPart s x c a d ≤ L*d^2 + N*waste s x := by
  have hn := lt_of_lt_of_le zero_lt_one h.scale
  have hh (e : E) (_ : e ∈ univ) :
      2*d*(x e * (-a*c e*residual s x e)) ≤ x e*(d^2/N) + N*(x e*(residual s x e)^2) := by
    have hu : a*c e ∈ Set.Icc (0:ℝ) 1 := ⟨mul_nonneg ha.1 (hc e).1,
      (mul_le_of_le_one_right ha.1 (hc e).2).trans ha.2⟩
    have hg := mul_le_mul_of_nonneg_left (scalar_absorb hn hu d (residual s x e)) (h.nn e)
    linarith only [hg]
  rw [linearPart,mul_sum]
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  refine add_le_add ?_ le_rfl
  exact (mul_le_mul_of_nonneg_right h.mass (by positivity : 0 ≤ d^2/N)).trans_eq (by field_simp;ring)

theorem Bounds.goal_var (h : Bounds s x N k L q)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hc : ∀ e, c e ∈ Set.Icc (0:ℝ) 1) :
    variancePart s x c a ≤ N*goalErr k L := by
  have hh (e : E) : 0 ≤ removal s x c e :=
    amount_nn _ (fun f => mul_nonneg (h.nn f) (hc f).1) _
  have hu (e : E) : removal s x c e ≤ k*L := by
    refine le_trans ?_ (h.span e)
    exact sum_le_sum fun f _ => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (h.nn _) (hc f).2) (hit_nn _ _ _)
  have he (e : E) (_ : e ∈ univ) :
      x e * (charge s x c a e)^2 ≤ x e * (1+k*L)^2 := by
    have h1 := mul_nonneg ha.1 (hh e)
    have h2 := (mul_le_of_le_one_left (hh e) ha.2).trans (hu e)
    have h3 : |charge s x c a e| ≤ 1+k*L := by
      rw [charge,abs_le]
      constructor <;> linarith only [(hc e).1,(hc e).2,h1,h2]
    apply mul_le_mul_of_nonneg_left _ (h.nn e)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h3 2
  refine (sum_le_sum he).trans ?_
  rw [← sum_mul,goalErr,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.mass (sq_nonneg _)

variable [DecidableEq E]

theorem objective_drift (h : Bounds s (weight s w M t) N k L q) (ht : t ≤ T)
    (hc : ∀ e, c e ∈ Set.Icc (0:ℝ) 1) :
    Drift (weight s w M t) M t (fun R u => (goal s w T c R u)^2)
      (L*(goal s w T c M t)^2 + (N*waste s (weight s w M t) + N*goalErr k L)) := by
  refine (discrepancy_drift h.nonempty w c M (target T 0 * ∑ e, w e * c e)
    (target_deriv T t)).mono ?_
  rw [← add_assoc]
  exact add_le_add (h.goal_linear (target_range ht) hc (goal s w T c M t))
    (h.goal_var (target_range ht) hc)

theorem objectives_drift (h : Bounds s (weight s w M t) N k L q) (ht : t ≤ T)
    {C : J → E → ℝ} (hc : ∀ j e, C j e ∈ Set.Icc (0:ℝ) 1) :
    Drift (weight s w M t) M t (goalEnergy s w T C)
      (L*goalEnergy s w T C M t + (Fintype.card J:ℝ)*
        (N*waste s (weight s w M t) + N*goalErr k L)) := by
  have hu := drift_sum (fun j => objective_drift h ht (hc j))
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ] at hu
  exact hu

end RandomTree.Rounding
