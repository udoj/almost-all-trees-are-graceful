import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! Density calculation for the two path distributions. Positions are
measured in doubled distance from the nearer end, and lengths in distance
from the largest length. The common lower cutoff is rescaled to zero. -/
noncomputable section
namespace RandomTree.Shear

def stationary (h x : ℝ) := if x ≤ 1-h^2 then min x (1-4*h) else 0

def affine (t x : ℝ) := (1+t-x)/(1+t)^2

variable {h t x : ℝ}

theorem affine_remainder (hx : x ∈ Set.Icc (0:ℝ) 1) (ht : |t| ≤ 1/4) :
    |affine t x - (1+t*(2*x-1)-x)| ≤ 4*t^2 := by
  have ht' := abs_le.mp ht
  have hh : 0 < 1+t := by linarith
  have he : affine t x - (1+t*(2*x-1)-x) =
      t^2*((1-3*x)+t*(1-2*x))/(1+t)^2 := by
    unfold affine
    field_simp
    ring
  have h₁ : |1-3*x| ≤ 2 := abs_le.mpr (by constructor <;> linarith [hx.1,hx.2])
  have h₂ : |1-2*x| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hx.1,hx.2])
  have h₃ : |(1-3*x)+t*(1-2*x)| ≤ 9/4 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith only [h₁,mul_le_mul ht h₂ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)]
  rw [he,abs_div,abs_mul,abs_of_nonneg (sq_nonneg t),abs_of_nonneg (sq_nonneg (1+t)),
    div_le_iff₀ (by positivity)]
  have hl : 9/4 ≤ 4*(1+t)^2 := by nlinarith [ht'.1]
  exact (mul_le_mul_of_nonneg_left (h₃.trans hl) (sq_nonneg t)).trans_eq (by ring)

theorem envelope_upper (hh : h ∈ Set.Icc (0:ℝ) (1/32)) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (ht : |t| ≤ 2*h) : min x (1-4*h) + max (affine t x) 0 ≤ 1+t*(2*x-1)+16*h^2 := by
  have hut : |t| ≤ 1/4 := by linarith [hh.2]
  rw [add_max]
  apply max_le
  · have ha := (abs_le.mp (affine_remainder hx hut)).2
    have ht₂ := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at ht₂
    linarith only [ha,min_le_left x (1-4*h),ht₂]
  have h₁ : |2*x-1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hx.1,hx.2])
  have h₂ : |t*(2*x-1)| ≤ 2*h := by
    rw [abs_mul]
    exact (mul_le_mul ht h₁ (abs_nonneg _) (by linarith [hh.1])).trans_eq (mul_one _)
  linarith only [min_le_right x (1-4*h),(abs_le.mp h₂).1,hh.1,sq_nonneg h]

end RandomTree.Shear
