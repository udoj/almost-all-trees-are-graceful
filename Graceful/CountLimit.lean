import Graceful.ColourCounts

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

open Real
theorem typical_limit (p : Law Hue) (hq : 0 < q) (hx : 0 < ξ) :
    Tendsto (fun m => prob (product fun _ : Index m => p)
      (fun x => ¬ Typical p q (cutoff (m+1) ξ) x)) atTop (𝓝 0) := by
  let β := tol q*ξ/400
  have ht := tol_pos hq
  have hb : 0 < β := by unfold β;positivity
  have hn : Tendsto (fun m : ℕ => m+1) atTop atTop := tendsto_atTop.2 fun b => by
    filter_upwards [eventually_ge_atTop b] with m hm;omega
  have hu := ((Reserve.exp_decay hb).comp hn).const_mul 3
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) hu
  · filter_upwards with m
    unfold prob mean
    exact sum_nonneg fun x _ => mul_nonneg (Law.pos _ _) (by dsimp only;split <;> norm_num)
  filter_upwards [eventually_ge_atTop 1] with m hm
  let j := cutoff (m+1) ξ
  let N : ℝ := ((m+1:ℕ):ℝ)
  have hN : 0 < N := by unfold N;positivity
  have hc : (Fintype.card (Index m):ℝ) ≤ 2*N := by simp [Index,Draw,N]
  have he : ∀ a i, exposure (surveys m j a) i ≤ 4*N/(2*N) := by
    intro a i
    have hh : 1 ≤ 4*N/(2*N) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    cases a <;> exact (sample_cost _ _ _).trans hh
  have hδ : β*N ≤ tol q*j/100 := by
    have ha : ξ*m ≤ j := by simpa [j,cutoff] using Nat.le_ceil (ξ*(m:ℝ))
    have h1 : N ≤ 2*m := by unfold N;exact_mod_cast (show m+1 ≤ 2*m by omega)
    unfold β
    linarith only [mul_le_mul_of_nonneg_left ha ht.le,
      mul_le_mul_of_nonneg_left h1 (mul_pos ht hx).le,show 0 ≤ tol q*ξ*m by positivity]
  have hh := Restricted.failure_tests (fun _ => p) (surveys m j)
    (by positivity) hc (by positivity) he (mul_pos hb hN)
  refine (prob_le _ (fun _ hf h => hf (typical_of_tests h hδ))).trans (hh.trans ?_)
  have hsize : (Fintype.card (Bool ⊕ Label m):ℝ) ≤ 3*N := by
    unfold N
    exact_mod_cast (show Fintype.card (Bool ⊕ Label m) ≤ 3*(m+1) by simp [Label];omega)
  have hx' : -((β*N)^2)*(2*N)/(2*(4*N)^2) = -((β*N)^2)/(16*N) := by
    field_simp;ring
  rw [hx']
  change _ ≤ 3*(N*2*exp (-((β*N)^2)/(16*N)))
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsize (by norm_num)) (by positivity)

theorem prob_either {α : Type} [Fintype α] (p : Law α) (P : α → Prop) :
    prob p P + prob p (fun x => ¬ P x) = 1 := by
  unfold prob mean
  rw [← sum_add_distrib,← p.total]
  apply sum_congr rfl
  intro i _
  by_cases h : P i <;> simp [h,p.total]

end RandomTree.Supply
