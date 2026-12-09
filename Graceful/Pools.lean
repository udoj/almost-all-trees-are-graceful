import Graceful.Traffic

noncomputable section
namespace RandomTree.Placement
open Finset Function Slot Fractional Rounding
open scoped Classical
variable {N : ℕ} {U : Finset (Slot N)} {O : Finset ↥U}

def marginal (F : Finset (PathIn U)) (i : ↥U) := F.filter fun e => i ∈ block U e
def freq (F : Finset (PathIn U)) (i : ↥U) : ℝ := (marginal F i).card / (F.card:ℝ)
def drawPath (F : Finset (PathIn U)) (e : PathIn U) : ℝ :=
  if e ∈ F then (F.card:ℝ)⁻¹ else 0

theorem draw_total {F : Finset (PathIn U)} (h : F.Nonempty) : ∑ e, drawPath F e = 1 := by
  have h' : (F.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  simp only [drawPath,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
    mul_inv_cancel₀ h']

theorem draw_load (F : Finset (PathIn U)) (i : ↥U) :
    loads (incidence U) (drawPath F) i = freq F i := by
  rw [load_eq]
  simp only [drawPath,incidence,matrix,inc,ite_mul,zero_mul,mul_ite,mul_one,mul_zero,
    ← sum_filter,sum_const,nsmul_eq_mul,freq,marginal,div_eq_mul_inv,filter_mem_eq_inter,
    univ_inter]
  have he : (univ.filter (fun e => i ∈ block U e)) ∩ F = F.filter fun e => i ∈ block U e := by
    ext e; simp [and_comm]
  rw [he]

theorem freq_nn (F : Finset (PathIn U)) (i : ↥U) : 0 ≤ freq F i := by unfold freq;positivity

theorem freq_zero {F : Finset (PathIn U)} {i : ↥U} (h : ∀ e ∈ F, i ∉ block U e) :
    freq F i = 0 := by rw [freq,marginal,filter_eq_empty_iff.mpr h];simp

/-- A uniform draw from each list supplies its indexing slot and uses
only ordinary slots for the other four roles. -/
structure Pools (O : Finset ↥U) where
  F : ↥U → Finset (PathIn U)
  through : ∀ i, ∀ e ∈ F i, i ∈ block U e
  other : ∀ i, ∀ e ∈ F i, ∀ l ∈ block U e, l ≠ i → l ∈ O
  μ : ℝ
  ν : ℝ
  R : ℝ
  positive : 0 < μ
  den : 0 < ν
  count : ∀ i, μ ≤ ((F i).card:ℝ)
  plentiful : ∀ i ∈ O, ν ≤ ((F i).card:ℝ)
  overlap : ∀ l ∈ O, ∑ i ∈ Oᶜ, freq (F i) l ≤ R
  hR : 0 ≤ R

variable (P : Pools O)
def Pools.sample (i : ↥U) := drawPath (P.F i)

theorem Pools.extra_eq (i l : ↥U) :
    extra (incidence U) P.sample i l = if i = l then 0 else freq (P.F i) l := by
  rw [extra,sample,draw_load,basis]
  by_cases he : i = l
  · subst l
    have hh : marginal (P.F i) i = P.F i := filter_true_of_mem (P.through i)
    have hn := (P.positive.trans_le (P.count i)).ne'
    simp [freq,hh,hn]
  simp [he]

theorem Pools.rare_exact (i l : ↥U) (hl : l ∉ O) :
    extra (incidence U) P.sample i l = 0 := by
  rw [P.extra_eq]
  split
  · rfl
  next hn => exact freq_zero fun e he hm => hl (P.other i e he l hm (Ne.symm hn))

theorem Pools.regular (hn : 0 < N) (i : ↥U) (hi : i ∈ O) (l : ↥U) :
    extra (incidence U) P.sample i l ≤ 80*N/P.ν := by
  rw [P.extra_eq]
  split
  · exact div_nonneg (by positivity) P.den.le
  next h =>
    have hs : marginal (P.F i) l ⊆ univ.filter (fun e => i ∈ block U e ∧ l ∈ block U e) := by
      intro e he
      obtain ⟨hf,hl⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_univ _,P.through i e hf,hl⟩
    have hb := (card_le_card hs).trans (block_pair U hn i l h)
    exact div_le_div₀ (by positivity) (by exact_mod_cast hb) P.den (P.plentiful i hi)

theorem Pools.rare_total (l : ↥U) :
    ∑ i ∈ Oᶜ, extra (incidence U) P.sample i l ≤ P.R := by
  by_cases h : l ∈ O
  · apply le_trans _ (P.overlap l h)
    apply sum_le_sum
    intro i _
    rw [P.extra_eq]
    split
    · exact freq_nn _ _
    exact le_rfl
  simpa only [fun i => P.rare_exact i l h,sum_const_zero] using P.hR

end RandomTree.Placement
