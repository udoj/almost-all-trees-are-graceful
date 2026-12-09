import Graceful.Trials

/-! An explicit finite version of the random restriction estimate. -/
noncomputable section
namespace RandomTree.Placement
open Finset Function Colour Real
open scoped Classical
variable {N : ℕ} {w : Triple N → ℝ} {B ε : ℝ}

theorem squares (hb : 0 ≤ B) (hw : ∀ z, |w z| ≤ B) (k : Key N) :
    (∑ i, exposure (trials w k) i ^ 2) ≤ 512 * (N:ℝ)^3 * B^2 := by
  have he (i : Draw N) : 0 ≤ exposure (trials w k) i :=
    sum_nonneg fun _ _ => by split <;> simp
  have hu := sum_le_sum (s:=univ) (fun i _ =>
    pow_le_pow_left₀ (he i) (trial_exposure hb hw k i) 2)
  refine hu.trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  push_cast
  ring

theorem total_cost (hn : 0 < N) (hb : 0 < B) (hw : ∀ z, |w z| ≤ B) (ε : ℝ) :
    (∑ k, cost (trials w k) (ε*N^2*B) (ε/(512*N*B))) ≤
      20*(N:ℝ) * exp (-(ε^2)*N/1024) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hc (k : Key N) : cost (trials w k) (ε*N^2*B) (ε/(512*N*B)) ≤
      2 * exp (-(ε^2)*N/1024) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    apply exp_le_exp.mpr
    refine le_trans (sub_le_sub_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (squares hb.le hw k) (sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 2)) _) ?_
    exact le_of_eq (by field_simp;ring)
  refine (sum_le_sum (s:=univ) (fun k _ => hc k)).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,card_univ,Key,Role,Draw,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin]
  push_cast
  ring

end RandomTree.Placement
