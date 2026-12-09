import Graceful.Choices

noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Slot Colour Real Filter
open scoped Classical Topology
variable {p : Law Hue} {q β : ℝ}

def Good (p : Law Hue) (q β : ℝ) {N : ℕ} (y : Draw N → Hue) :=
  stocked q y ∧ routes q y ∧ pairsOK p (β*N) y

theorem exp_decay (hc : 0 < β) :
    Tendsto (fun N : ℕ => (N:ℝ)*2*exp (-((β*N)^2)/(16*N))) atTop (𝓝 0) := by
  let c := β^2/16
  have hh : 0 < c := by unfold c;positivity
  have ht := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hh)).const_mul (2/c)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  simp only [comp_apply,pow_one]
  rw [show -((β*N)^2)/(16*N) = -(c*N) by dsimp [c];field_simp;ring]
  field_simp
  ring

theorem good_limit (hq : 0 < q) (hp : ∀ i, q ≤ p.mass i) (hb : 0 < β) :
    Tendsto (fun n : ℕ => prob (product fun _ : Draw n => p) (fun y => ¬ Good p q β y))
      atTop (𝓝 0) := by
  have ht := ((sample_limit hq).add (sample_limit hq)).add (exp_decay hb)
  rw [zero_add,zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) ht
  · filter_upwards with n
    unfold prob mean
    apply sum_nonneg
    intro x _
    exact mul_nonneg (Law.pos _ _) (by dsimp only;split <;> norm_num)
  filter_upwards [eventually_ge_atTop 1000] with n hn
  have h₀ : 0 < n := by omega
  have hp' : 0 < β*n := mul_pos hb (by exact_mod_cast h₀)
  let P := product fun _ : Draw n => p
  have h₁ := Prune.prob_split P (fun y => ¬ (stocked q y ∧ routes q y))
    (fun y => ¬ stocked q y) (fun y => ¬ routes q y) (fun _ h => not_and_or.mp h)
  have h₂ := Prune.prob_split P (fun y => ¬ Good p q β y)
    (fun y => ¬ (stocked q y ∧ routes q y)) (fun y => ¬ pairsOK p (β*n) y) (by
      intro y h
      unfold Good at h
      rw [← and_assoc] at h
      exact not_and_or.mp h)
  exact h₂.trans (add_le_add (h₁.trans (add_le_add (stock_bound hq hp hn)
    (routes_bound hq hp hn))) (pairs_bound p h₀ hp'))

theorem thinning_limit (hd : 0 < β) (C : ℝ) :
    Tendsto (fun N : ℕ => C*N*errorProb N (β*N)) atTop (𝓝 0) := by
  let c := β^2/2
  have hh : 0 < c := by unfold c;positivity
  have ht := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hh)).const_mul (2*C/c)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  simp only [comp_apply,pow_one,errorProb]
  rw [show -((β*N)^2)*N/(2*(N:ℝ)^2) = -(c*N) by dsimp [c];field_simp;ring]
  field_simp
  ring

end RandomTree.Reserve
