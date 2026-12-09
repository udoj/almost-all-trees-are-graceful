import Graceful.FromColour

/-! Numerical bounds for the correction of the five path loads, with the
constants of Sections 3 and 4. Here m is the number of edges. -/
noncomputable section
namespace RandomTree.Placement
open Finset Function Slot Fractional Colour
open scoped Classical
variable {m β ε μ ν R B C : ℝ}

theorem spread_budget (hm : 0 < m) (hb : 0 < β) (n : ℝ) (hn : n ≤ 2*m)
    (hp : 5*β*m^2 ≤ ν) (hr : R ≤ 4/β) :
    906*ε^2*m*(80*n/ν) + 252*ε^2*R ≤ 32*(1200*ε^2)/β := by
  have hu : 80*n/ν ≤ 32/(β*m) := by
    have hv : 0 < ν := lt_of_lt_of_le (by positivity) hp
    rw [div_le_div_iff₀ hv (by positivity)]
    nlinarith only [hp,mul_le_mul_of_nonneg_right hn (show 0 ≤ β*m by positivity)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
    (mul_le_mul_of_nonneg_left hr (by positivity))).trans ?_
  calc
    _ = (906*32+252*4)*ε^2/β := by field_simp;ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ε]) hb.le

theorem correction_cost {f c g k n : ℝ} (hm : 0 < m) (hb : 0 < β) (hb' : β ≤ 1)
    (hf : β*m^3 ≤ f) (hc : β*m ≤ c) (hg : β*m ≤ g) (hk : β*m ≤ k)
    (hn : n ≤ 5*m) (hn' : 0 ≤ n) {Δ M : ℝ} (hd : 0 ≤ Δ) (h : M ≤ m*Δ) :
    M*f⁻¹ + (32*Δ/β+M*(16/(β*m)))*((c*g*k)⁻¹*(2*n)*6) ≤
      4096*Δ/(β^4*m^2) := by
  have ht : β^3*m^3 ≤ c*g*k := by
    rw [mul_comm (β^3),← mul_pow,mul_comm m,pow_succ,sq]
    have hp : 0 ≤ β*m := by positivity
    exact mul_le_mul (mul_le_mul hc hg hp (hp.trans hc)) hk hp
      (mul_nonneg (hp.trans hc) (hp.trans hg))
  have hm1 : M*f⁻¹ ≤ Δ/(β*m^2) := by
    have hi : f⁻¹ ≤ (β*m^3)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hf
    have hf' : 0 < f := lt_of_lt_of_le (by positivity) hf
    refine (mul_le_mul h hi (by positivity) (by positivity)).trans ?_
    apply le_of_eq
    field_simp
    ring
  have hm2 : 32*Δ/β+M*(16/(β*m)) ≤ 48*Δ/β := by
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (by positivity))).trans ?_
    apply le_of_eq
    field_simp
    ring
  have hcost : (c*g*k)⁻¹*(2*n)*6 ≤ 60/(β^3*m^2) := by
    have hi : (c*g*k)⁻¹ ≤ (β^3*m^3)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) ht
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hi
      (mul_le_mul_of_nonneg_left hn (by norm_num)) (by positivity) (by positivity))
      (by norm_num)).trans ?_
    apply le_of_eq
    field_simp
    ring
  have hpos : 0 < c*g*k := lt_of_lt_of_le (by positivity) ht
  refine (add_le_add hm1 (mul_le_mul hm2 hcost (by positivity) (by positivity))).trans ?_
  have hβ := pow_le_one₀ hb.le hb' (n:=3)
  calc
    _ = (β^3*Δ + 48*60*Δ)/(β^4*m^2) := by field_simp;ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right hβ hd, hd]) (by positivity)

theorem correction_ratio (hm : 0 < m) (hb : 0 < β) (he : 0 < ε)
    (he' : ε ≤ β^4 / 10^9) :
    4096*(1200*ε^2)/(β^4*m^2) < (ε/(32*m^2))/6 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10^9)] at he'
  rw [show ε / (32*m^2) / 6 = ε / (32*m^2*6) by ring, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hx : 4096*1200*32*6*ε < β^4 := by linarith
  nlinarith only [mul_lt_mul_of_pos_right hx (show 0 < ε*m^2 by positivity)]

theorem weight_cap (hm : 0 < m) (hb : 0 < β) (hB : 0 ≤ B)
    {x ξ n : ℝ} (hx : x ≤ B/m^2) (hn : 0 < n) (hn' : n ≤ 2*m) (hξ : 0 < ξ)
    (hp : β*ξ*m^2 ≤ μ) (hC : 8*(B+5/(β*ξ)) ≤ C) :
    2*(x + 5/μ) ≤ C/n^2 := by
  have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 5) (by positivity) hp
  refine (mul_le_mul_of_nonneg_left (add_le_add hx h) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hC' : 0 < C := lt_of_lt_of_le (by positivity) hC
  apply le_trans _ (div_le_div₀ (by positivity) hC (by positivity) (pow_le_pow_left₀ hn.le hn' 2))
  apply le_of_eq
  field_simp
  ring

end RandomTree.Placement
