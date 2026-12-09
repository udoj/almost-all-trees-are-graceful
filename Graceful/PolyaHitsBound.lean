import Graceful.PolyaIdentities

/-! Uniform bounds on perturbing the radius of the tree series. -/
noncomputable section
namespace RandomTree.Shapes
open Finset Filter
open scoped Classical Topology

variable {r t w : ℝ}

theorem perturbed_radius (hr : 0 < r) (hr' : r ≤ 1/2) (ht : 0 ≤ t) (ht' : t ≤ 1/10) :
    r*(1+t) ≤ 3/4 ∧ (r*(1+t))^2 ≤ (3/4)*r := by
  have hh : r*(1+t) ≤ 1/2*(1+1/10) :=
    mul_le_mul hr' (by linarith only [ht']) (by positivity) (by norm_num)
  have hh' := mul_le_mul hh (show 1+t ≤ 1+1/10 by linarith only [ht']) (by positivity)
    (by norm_num)
  refine ⟨by linarith only [hh],?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hh' hr.le, hr]

private theorem power_change (hr : 0 < r) (ht : 0 ≤ t) (n : ℕ) :
    (r*(1+t))^n - r^n ≤ (n:ℝ)*t*(r*(1+t))^n := by
  let z := r*(1+t)
  have hz : 0 < z := by unfold z; positivity
  have hrz : r ≤ z := by unfold z; nlinarith only [hr, ht]
  change z^n-r^n ≤ (n:ℝ)*t*z^n
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = z*(z^n-r^n) + t*r^(n+1) := by unfold z;ring
      _ ≤ z*((n:ℝ)*t*z^n) + t*z^(n+1) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hz.le)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrz _) ht)
      _ = _ := by push_cast;ring

private theorem perturbed_square (hr : 0 < r) (hr' : r ≤ 1/2) (ht : 0 ≤ t)
    (ht' : t ≤ 1/10) (n : ℕ) :
    (n:ℝ)*((r*(1+t))^n)^2 ≤ 3*r^n := by
  have h : (n:ℝ)*(3/4:ℝ)^n ≤ 3 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := pow_le_one₀ (n:=n) (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
      push_cast
      rw [pow_succ]
      linarith only [ih,hh]
  have hh := pow_le_pow_left₀ (sq_nonneg _) (perturbed_radius hr hr' ht ht').2 n
  rw [← pow_mul, Nat.mul_comm 2, pow_mul, mul_pow (3/4 : ℝ) r] at hh
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem ratio_error (hr : 0 < r) (hr' : r ≤ 1/2) (ht : 0 ≤ t) (ht' : t ≤ 1/10)
    {n : ℕ} (hn : 0 < n) (hw : 0 ≤ w) (hu : w ≤ (r*(1+t))^n) :
    (w-r^n)/(1-w) ≤ w-r^n + 12*t*r^n := by
  let z := r*(1+t)
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ 3/4 := (perturbed_radius hr hr' ht ht').1
  have hw' := hu.trans ((pow_le_of_le_one hz.le (by linarith only [hz']) hn.ne').trans hz')
  have hl : w * (w-r^n) ≤ 3*t*r^n := by
    calc
      _ ≤ w * ((n:ℝ)*t*z^n) :=
        mul_le_mul_of_nonneg_left ((sub_le_sub hu (le_refl (r^n))).trans (power_change hr ht n)) hw
      _ ≤ z^n * ((n:ℝ)*t*z^n) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = t * ((n:ℝ)*(z^n)^2) := by ring
      _ ≤ t * (3*r^n) := mul_le_mul_of_nonneg_left (perturbed_square hr hr' ht ht' n) ht
      _ = _ := by ring
  rw [div_le_iff₀ (by linarith only [hw'] : 0 < 1-w)]
  linarith only [hl,mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ t*r^n)]

end RandomTree.Shapes
