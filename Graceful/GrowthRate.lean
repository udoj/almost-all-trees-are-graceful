import Graceful.GrowthCritical
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Passing from a larger convergence radius for exceptions to an
exponential bound, allowing a factor n in the comparison of counts. -/
noncomputable section
namespace RandomTree.Shapes
open Finset Filter Real
open scoped Classical Topology

theorem absorb_order {w z : ℝ} (hw : 0 < w) (hz : w < z) (M : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, M * n * (w/z)^n ≤ exp (-c*n) := by
  let c := log (z/w) / 2
  have hc : 0 < c := half_pos (log_pos ((one_lt_div hw).mpr hz))
  have h₀ : 0 < z := hw.trans hz
  have he : exp (-c+-c) = w/z := by
    rw [show -c+-c = -log (z/w) by unfold c;ring,exp_neg,exp_log (by positivity),inv_div]
  have ht := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul (M/c)
  rw [mul_zero] at ht
  refine ⟨c,hc,?_⟩
  filter_upwards [(tendsto_order.mp ht).2 1 zero_lt_one] with n hn
  simp only [Function.comp_apply,pow_one] at hn
  have hh : M * n * exp (-c*n) ≤ 1 := by
    apply le_trans _ hn.le
    rw [neg_mul]
    exact le_of_eq (by field_simp;ring)
  rw [← he,← exp_nat_mul,mul_add,mul_comm (n:ℝ) (-c),exp_add,← mul_assoc]
  exact mul_le_of_le_one_left (exp_pos _).le hh

theorem Species.exception_rate {T : Type} (S : Species T)
    (bad : T → Prop) (num den : ℕ → ℕ)
    (hnum : ∀ n, num n ≤ ((S.level n).filter bad).card)
    (hden : ∀ n, (S.level n).card ≤ n * den n)
    {r z : ℝ} (hr : 0 < r) (hz : r < z)
    (lower : ∀ w : ℝ, r < w → ∀ᶠ n : ℕ in atTop, 1 ≤ ((S.level n).card : ℝ) * w^n)
    (hs : Summable fun x : T => if bad x then z ^ S.size x else (0:ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (num n:ℝ) ≤ Real.exp (-c*n) * (den n:ℝ) := by
  obtain ⟨w,hw,hz'⟩ := exists_between hz
  have hw' := hr.trans hw
  have hz₀ := hr.trans hz
  let f (x : T) := if bad x then z ^ S.size x else (0:ℝ)
  let M := ∑' x, f x
  obtain ⟨c,hc,ht⟩ := absorb_order hw' hz' M
  refine ⟨c,hc,?_⟩
  filter_upwards [lower w hw,ht] with n hn ht'
  have h₁ : 1 ≤ (n:ℝ)*den n*w^n := hn.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hden n) (pow_pos hw' _).le)
  let B := (S.level n).filter bad
  have h₂ : (num n:ℝ) * z^n ≤ M := by
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hnum n)) (pow_pos hz₀ n).le).trans
    have he : ∑ x ∈ B, f x = (B.card:ℝ)*z^n := by
      refine (sum_congr rfl (g:=fun _ => z^n) ?_).trans (by simp)
      intro x hx
      obtain ⟨h₃,h₄⟩ := mem_filter.mp hx
      simp [f,h₄,S.mem_level.mp h₃]
    exact he.ge.trans (hs.sum_le_tsum B (by intros;unfold f;split <;> positivity))
  calc
    (num n:ℝ) ≤ (num n:ℝ) * ((n:ℝ)*den n*w^n) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) h₁
    _ = ((num n:ℝ) * z^n) * n * (w/z)^n * den n := by
      rw [div_pow]
      field_simp;ring
    _ ≤ M * n * (w/z)^n * den n := by gcongr
    _ ≤ exp (-c*n) * den n := mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg _)

end RandomTree.Shapes
