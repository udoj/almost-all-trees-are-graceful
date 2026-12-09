import Graceful.SpanWeights
import Graceful.GrowthGap
import Graceful.BareSaturation

/-! Moving the size variable a little below its critical value makes
the total weight of unrestricted roots strictly less than one.
The resulting gain is larger than the cost of marking visited vertices. -/
noncomputable section
namespace RandomTree.Shapes.Species
open Finset Filter
open scoped Classical Topology
variable {T : Type} (S : Species T) {r z a A s : ℝ}

/-- The size variable decreases by order u. Marking vertices costs
order u, whereas the deficit of the unmarked sum is at least √(ru). -/
theorem choose_tilt (hr : 0 < r) (hr' : r ≤ 1/2)
    (hs : Summable (fun x : T => r ^ S.size x))
    (hm : (∑' x : T, r ^ S.size x) ≤ 1) (d : ℕ) :
    ∃ (z a b : ℝ), 0 < z ∧ z < r ∧ 1 < a ∧ 1 < b ∧ z*a < 1 ∧ r < z*b ∧ b^d ≤ a ∧
      Summable (S.wt z a (S.liftCount S.bare)) ∧
      (∑' x, S.wt z a (S.liftCount S.bare) x) < 1 := by
  let K := 2 * (2:ℝ)^d
  let C := 200*K/r
  have hK : 0 < K := by unfold K;positivity
  have hC : 0 < C := by unfold C;positivity
  obtain ⟨u,hu,h⟩ := exists_between (show (0:ℝ) < min (1/2) (min ((r/20)/C) (r/(2*C)^2))
    from lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  obtain ⟨hu',h₁,h₂⟩ := (lt_min_iff.mp h).imp_right lt_min_iff.mp
  let z := r*(1-u)
  let b := 1+2*u
  let t := K*u
  let η := C*u
  have hz : 0 < z := mul_pos hr (by linarith)
  have hzr : z < r := mul_lt_of_lt_one_right hr (by linarith)
  have hhalf : r ≤ 2*z := by unfold z;nlinarith only [hu',hr]
  have he : 0 < η := mul_pos hC hu
  have he' : η ≤ z/10 := by
    unfold η
    linarith only [hhalf,(lt_div_iff₀ hC).mp h₁]
  have ht : 0 < t := mul_pos hK hu
  have ht' : 100*t ≤ z*η := by
    have hh : C*r = 200*K := div_mul_cancel₀ _ hr.ne'
    unfold η t
    linarith only [congrArg (fun x => x*u) hh,mul_le_mul_of_nonneg_right hhalf (mul_pos hC hu).le]
  have hz' := hzr.le.trans hr'
  have hza : z*(1+t) < 1 := by
    have ht₀ : t ≤ 1/10 := by linarith only [ht',mul_le_mul_of_nonneg_right hz' he.le,he',hz']
    exact (perturbed_radius hz hz' ht.le ht₀).1.trans_lt (by norm_num)
  have hy : r < z*b := by
    change r < r*(1-u)*(1+2*u)
    rw [mul_assoc]
    exact lt_mul_of_one_lt_right hr (by nlinarith only [hu,hu'])
  have hb : 1 < b := by unfold b;linarith
  have hd : b^d ≤ 1+t := by
    change b^d ≤ 1+2*2^d*u
    suffices ∀ k : ℕ, b^k ≤ 1+2*2^k*u from this d
    intro k
    induction k with
    | zero => simp;linarith
    | succ k ih =>
      have hpow := pow_le_pow_left₀ (zero_le_one.trans hb.le)
        (show b ≤ 2 by unfold b;linarith) k
      rw [pow_succ,pow_succ]
      have hbe : b^k*b = b^k + 2*u*b^k := by unfold b;ring
      linarith only [hbe,ih,mul_le_mul_of_nonneg_left hpow hu.le]
  have hle : ∀ x, z ^ S.size x ≤ r ^ S.size x := fun _ => pow_le_pow_left₀ hz.le hzr.le _
  have hs' := hs.of_nonneg_of_le (fun _ => pow_nonneg hz.le _) hle
  have hm' := (hs'.tsum_le_tsum hle hs).trans hm
  obtain ⟨hf,hf'⟩ := S.marked_bound hz hz' hs' hm' he he' ht.le ht'
  refine ⟨z,1+t,b,hz,hzr,by linarith,hb,hza,hy,hd,hf,hf'.trans_lt ?_⟩
  have hsq : (2*η)^2 < (1 - ∑' x, z^S.size x)^2 := by
    apply lt_of_lt_of_le _ (S.gap hr hr' hs hm hz hzr)
    unfold η z
    linarith only [mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity : 0 < (2*C)^2)).mp h₂) hu]
  nlinarith only [hsq,hm']

end RandomTree.Shapes.Species
