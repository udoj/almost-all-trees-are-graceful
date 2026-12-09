import Graceful.Matching

/-! The bounded-rank, bounded-objective rounding result used in both matchings.
The number of edges is unrestricted. The size threshold is uniform in all
hypergraphs with the specified constants. -/
noncomputable section
namespace RandomTree.Rounding
open Finset Real
open scoped Classical
variable {N k B T D ε : ℝ}

def threshold (r : ℕ) (k B D ε : ℝ) : ℝ :=
  let T := 2*D/ε
  T^2 * factor r k B T

theorem error_bound {u v R : ℝ} (hn : 0 < N) (ht : 0 < T) (hv : v ∈ Set.Icc (0:ℝ) N)
    (hr : T^2 * R ≤ N) (hu : (u - target T 0 * v)^2 ≤ N * R) :
    |u-v| * T ≤ 2*N := by
  have h1 : |u-target T 0*v| * T ≤ N := by
    have h2 : (|u-target T 0*v| * T)^2 ≤ N^2 := by
      rw [mul_pow,sq_abs]
      refine (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans ?_
      linarith only [mul_le_mul_of_nonneg_left hr hn.le]
    nlinarith only [h2,hn]
  have h2 : |target T 0*v-v| * T ≤ N := by
    have he : exp (-T)*T ≤ 1 := by
      rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
      linarith only [add_one_le_exp T]
    have hz : target T 0*v-v = -(exp (-T)*v) := by unfold target;rw [zero_sub];ring
    rw [hz,abs_neg,abs_of_nonneg (mul_nonneg (exp_pos _).le hv.1),mul_right_comm]
    exact (mul_le_of_le_one_left hv.1 he).trans hv.2
  refine (mul_le_mul_of_nonneg_right (abs_sub_le u (target T 0*v) v) ht.le).trans ?_
  rw [add_mul,two_mul]
  exact add_le_add h1 h2

variable {V E J : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype J]
  {s : E → Finset V} {w : E → ℝ} {C : J → E → ℝ}

theorem Packing.total (h : Packing s w N k B) {c : E → ℝ} (hc : ∀ e, c e ∈ Set.Icc (0:ℝ) 1) :
    (∑ e, w e * c e) ∈ Set.Icc (0:ℝ) N := by
  refine ⟨sum_nonneg (fun e _ => mul_nonneg (h.nn e) (hc e).1),?_⟩
  refine (sum_le_sum (s:=univ) (fun e _ => mul_le_of_le_one_right (h.nn e) (hc e).2)).trans ?_
  simpa using mass_le h.size h.nonempty h.nn h.cap zero_le_one

variable [DecidableEq E]

theorem round (h : Packing s w N k B) (hd : 0 < D) (he : 0 < ε)
    (hc : ∀ j e, C j e ∈ Set.Icc (0:ℝ) D)
    (hn : threshold (Fintype.card J) k B D ε ≤ N) :
    ∃ M : Finset E, Matching s M ∧ ∀ j,
      |(∑ e ∈ M, C j e) - (∑ e, w e*C j e)| ≤ ε*N := by
  let T := 2*D/ε
  have ht : 0 < T := by unfold T; positivity
  let A := fun j e => D⁻¹ * C j e
  have ha (j : J) (e : E) : A j e ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨mul_nonneg (inv_nonneg.mpr hd.le) (hc j e).1,?_⟩
    rw [show A j e = D⁻¹ * C j e by rfl,inv_mul_le_iff₀ hd,mul_one]
    exact (hc j e).2
  obtain ⟨M,hm,hu⟩ := simultaneous h ht.le ha
  refine ⟨M,hm,?_⟩
  intro j
  have h₁ := error_bound (lt_of_lt_of_le zero_lt_one h.scale) ht (h.total (ha j)) hn (hu j)
  have h₂ : (∑ e, w e*A j e) = D⁻¹ * ∑ e, w e*C j e := by
    simp only [A,mul_sum,mul_left_comm _ D⁻¹]
  rw [h₂,show (∑ e ∈ M, A j e) = D⁻¹ * ∑ e ∈ M, C j e from (mul_sum _ _ _).symm,
    ← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hd)] at h₁
  unfold T at h₁
  field_simp at h₁
  rw [div_le_iff₀ (mul_pos hd he)] at h₁
  apply le_of_mul_le_mul_left _ hd
  linarith only [h₁]

end RandomTree.Rounding
