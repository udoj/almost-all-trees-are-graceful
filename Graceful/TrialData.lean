import Graceful.Pools
import Graceful.Perfect

noncomputable section
namespace RandomTree.Placement
open Finset Function Slot Fractional Rounding
open scoped Classical
variable {N r : ℕ} {U : Finset (Slot N)} {O : Finset ↥U} {C : ℝ}

theorem Pools.contribution (P : Pools O) {u : PathIn U → ℝ} (hu : ∀ e, 0 ≤ u e)
    (e : PathIn U) :
    ∑ i, shortfall (incidence U) u i * P.sample i e ≤ 5/P.μ := by
  have hb (i : ↥U) : shortfall (incidence U) u i ≤ 1 := by
    unfold shortfall
    apply sub_le_self
    rw [load_eq]
    exact load_nn (block U) hu i
  have hi (i : ↥U) : shortfall (incidence U) u i * P.sample i e ≤
      if i ∈ block U e then P.μ⁻¹ else 0 := by
    rw [Pools.sample,drawPath]
    split
    next h =>
      rw [if_pos (P.through i e h)]
      exact (mul_le_of_le_one_left (by positivity) (hb i)).trans
        (by simpa only [one_div] using one_div_le_one_div_of_le P.positive (P.count i))
    rw [mul_zero]
    split
    · exact inv_nonneg.mpr P.positive.le
    exact le_rfl
  have hz : (block U e).card = 5 := (within_card (legal e).1).trans (path_size e)
  apply (sum_le_sum (s:=univ) fun i _ => hi i).trans
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,hz,div_eq_mul_inv]
  norm_num

/-- The numerical input to the finite completion argument. -/
structure TrialData (U : Finset (Slot N)) (r : ℕ) (C : ℝ) where
  O : Finset ↥U
  P : Pools O
  T : Fin 3 → Finset ↥U
  c : ℕ
  k : ℕ
  g : ℕ
  hc : 0 < c
  hk : 0 < k
  hg : 0 < g
  centres : ∀ j, (T j).card = c
  comparisons : ∀ i ∈ O, ∀ t ∈ T (side U i), g ≤ (common O k i t).card
  F : Finset (PathIn U)
  nonempty : F.Nonempty
  inside : ∀ e ∈ F, ordinary O e
  a : ℝ
  ha : 0 ≤ a
  freq_bound : ∀ i, freq F i ≤ a
  u : PathIn U → ℝ
  B : ℝ
  b : ℝ
  δ : ℝ
  hd : 0 ≤ δ
  hb : 0 ≤ b
  budget : B*(80*N/P.ν)+b*P.R ≤ δ
  nn : ∀ e, 0 ≤ u e
  submatch : ∀ i, loads (incidence U) u i ≤ 1
  total : ∑ i, shortfall (incidence U) u i ≤ B
  rare : ∀ i ∉ O, shortfall (incidence U) u i ≤ b
  floor : ∀ e, ordinary O e →
    (4/5*B)*(F.card:ℝ)⁻¹ + (δ+(4/5*B)*a)*(((c:ℝ)*g*k)⁻¹*(2*(Fintype.card ↥U:ℝ))*6) ≤ u e
  cap : ∀ e, 2*(u e + 5/P.μ) ≤ C/N^2

variable (H : TrialData U r C)
def TrialData.spread (hn : 0 < N) : Spread (incidence U) H.O H.δ where
  u := H.u
  σ := H.P.sample
  B := H.B
  b := H.b
  L := 80*N/H.P.ν
  R := H.P.R
  hL := div_nonneg (by positivity) H.P.den.le
  hb := H.hb
  budget := H.budget
  slack i := sub_nonneg.mpr (H.submatch i)
  total := (sum_le_sum_of_subset_of_nonneg (subset_univ H.O)
    (fun i _ _ => sub_nonneg.mpr (H.submatch i))).trans H.total
  exceptional := H.rare
  nonneg i e := by unfold Pools.sample drawPath;split <;> positivity
  through i l := by rw [H.P.extra_eq];split;exact le_rfl;exact freq_nn _ _
  localize := H.P.rare_exact
  ordinary := H.P.regular hn
  rare l := by
    apply le_trans _ (H.P.rare_total l)
    apply le_of_eq
    apply sum_congr _ (fun _ _ => rfl)
    ext i
    simp

theorem TrialData.repair_data (H : TrialData U r C) (hn : 0 < N) : Nonempty (RepairData U r C) := by
  obtain ⟨W,hc,hk,hg,hw⟩ := from_counts H.hk H.hc H.hg H.T H.centres H.comparisons
  have hsum := sum_nonneg (s:=univ) (f:=shortfall (incidence U) H.u)
    (fun i _ => sub_nonneg.mpr (H.submatch i))
  have hB := hsum.trans H.total
  have hM : 0 ≤ 4/5*H.B := by positivity
  refine ⟨⟨H.O,H.δ,H.a,H.hd,H.ha,H.spread hn,W,drawPath H.F,draw_total H.nonempty,?_,?_,4/5*H.B,hM,?_,?_,?_⟩⟩
  · intro i
    rw [draw_load,abs_of_nonneg (freq_nn _ _)]
    exact H.freq_bound i
  · intro i hi
    rw [draw_load]
    exact freq_zero fun e he he' => hi (H.inside e he he')
  · intro h
    have hx (e : PathIn U) : ∑ i, incidence U e i = 5 := by
      have hh : (block U e).card = 5 := (within_card (legal e).1).trans (path_size e)
      simp only [incidence,matrix,inc,sum_boole,filter_mem_eq_inter,univ_inter,hh,Nat.cast_ofNat]
    have hp (i : ↥U) : ∑ e, (H.spread hn).σ i e = 1 := by
      apply draw_total
      exact card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (H.P.positive.trans_le (H.P.count i)))
    rw [(H.spread hn).excess_mass h hx hp]
    change |4/5 * ∑ i, shortfall (incidence U) H.u i| ≤ _
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left H.total (by norm_num)
  · intro e
    have h₁ : 0 ≤ H.δ + (4/5*H.B)*H.a := by have := H.hd;have := H.ha;positivity
    have h₂ : 0 ≤ W.rate * (2*(Fintype.card ↥U:ℝ)) := by unfold Comparisons.rate;positivity
    have h₃ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (uses_bound W hw e) h₂) h₁
    apply (add_le_add le_rfl h₃).trans
    change _ ≤ H.u e
    split
    next ho =>
      have h₄ : |drawPath H.F e| ≤ (H.F.card:ℝ)⁻¹ := by
        unfold drawPath
        split
        · rw [abs_of_nonneg (by positivity)]
        rw [abs_zero];positivity
      rw [Comparisons.rate,hc,hk,hg]
      exact (add_le_add (mul_le_mul_of_nonneg_left h₄
        hM) le_rfl).trans (H.floor e ho)
    next ho =>
      have he : e ∉ H.F := fun h => ho (H.inside e h)
      simpa only [drawPath,if_neg he,abs_zero,mul_zero,add_zero] using H.nn e
  intro e
  apply le_trans _ (H.cap e)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Spread.filled,Pi.add_apply,sum_apply]
  exact add_le_add le_rfl (H.P.contribution H.nn e)

end RandomTree.Placement
