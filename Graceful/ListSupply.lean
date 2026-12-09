import Graceful.EditedSupply
import Graceful.JointRows

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

open Real

theorem eventual_size (hq : 0 < q) (ht : q < 1/100) (hx : RangeOK q ξ)
    (hp : ∀ i, q ≤ p.mass i) :
    ∀ᶠ m : ℕ in atTop, Size m (cutoff (m+1) ξ) q ξ p := by
  have he : accuracy q ≤ 1/100 := by
    unfold accuracy
    linarith only [pow_le_one₀ (Placement.density_pos hq).le (density_small hq (by linarith)) (n:=4)]
  have he' := accuracy_pos hq
  have hx' := hx.1
  have hu : ξ ≤ 1/100 := by
    linarith only [hx.2.1,pow_le_pow_left₀ he'.le he 2]
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop 100,
    (hn.const_mul_atTop hx').eventually (eventually_ge_atTop 10000),
    (hn.const_mul_atTop (show 0 < q^5 by positivity)).eventually (eventually_ge_atTop (10^8))] with m hm h1 h2
  have h0 : cutoff (m+1) ξ = ⌈ξ*m⌉₊ := by simp [cutoff]
  rw [h0]
  have hl := Nat.le_ceil (ξ*m)
  have hm' : 100 ≤ (m:ℝ) := by exact_mod_cast hm
  refine ⟨hq,ht,hx',hp,hl,?_,?_,h2,?_⟩
  · exact_mod_cast (show 10*(⌈ξ*m⌉₊:ℝ) ≤ m by
      linarith only [Nat.ceil_lt_add_one (show 0 ≤ ξ*m by positivity),hm',
        mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) m)])
  · exact_mod_cast (show 10000 ≤ (⌈ξ*m⌉₊:ℝ) from le_trans h1 hl)
  unfold tolerance
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ he'.le (by linarith))) (by positivity)

theorem failure_limit (hq : 0 < q) (hx : 0 < ξ) :
    Tendsto (fun m : ℕ => 80*(m:ℝ)^2*exp (-(rate q ξ*m))) atTop (𝓝 0) := by
  have hc : 0 < rate q ξ := by unfold rate;positivity
  have ht := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul (80/(rate q ξ)^2)
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro n
  simp only [comp_apply]
  field_simp
  ring

end RandomTree.Supply
