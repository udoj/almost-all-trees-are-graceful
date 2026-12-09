import Graceful.Shear
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-! Integer version of (8). Using the smallest contributing index removes
the two real endpoints and the auxiliary variable u_* from the calculation. -/
noncomputable section
namespace RandomTree.Shear
open Finset
open scoped Classical
variable {α s σ B : ℝ}

theorem window_arithmetic (ha : 98/100 ≤ α) (ha' : α ≤ 102/100)
    (hp : 0 < σ) (hp' : σ ≤ 1/1000) (hs : 0 ≤ s) (hs' : s ≤ σ*(1+4*σ))
    {t n : ℝ} (ht : 0 ≤ t) (hm : 1 ≤ σ^2*t)
    (hn : n*(α-2*s) ≤ 4*s*t+(α-2*s)) :
    n/(4*σ*t-2) ≤ 1/α+10*σ := by
  have h2 : s ≤ 2*σ := by nlinarith
  have hd : 97/100 ≤ (α-2*s) := by linarith
  have hd' : (α-2*s) ≤ 102/100 := by linarith
  have hd0 : 0 < (α-2*s) := lt_of_lt_of_le (by norm_num) hd
  have ha0 : 0 < α := by linarith
  have hda : 98/100*(97/100) ≤ α*(α-2*s) :=
    mul_le_mul ha hd (by norm_num) ha0.le
  have hsl : σ ≤ (α-2*s)*(1+10*α*σ)-α*(1+4*σ) := by
    linarith only [h2,hp,mul_le_mul_of_nonneg_right hda hp.le,
      mul_le_mul_of_nonneg_right ha' hp.le]
  have h3 : α*s + σ^2 ≤ σ*(α-2*s)*(1+10*α*σ) := by
    linarith only [mul_le_mul_of_nonneg_left hsl hp.le,mul_le_mul_of_nonneg_left hs' ha0.le]
  have hu : α*(α-2*s) + 2*(α-2*s)*(1+10*α*σ) ≤ 4 := by
    have h1 : α*σ ≤ 102/100*(1/1000) := mul_le_mul ha' hp' hp.le (by norm_num)
    linarith only [mul_le_mul ha' hd' hd0.le (by norm_num),
      mul_le_mul hd' h1 (by positivity) (by norm_num),hd']
  have hden : 0 < 4*σ*t-2 := by
    have h4 := mul_le_mul_of_nonneg_right (show σ^2 ≤ σ by nlinarith) ht
    linarith
  rw [div_le_iff₀ hden]
  apply le_of_mul_le_mul_left _ (show 0 < α*(α-2*s) by positivity)
  have he : α*(α-2*s)*((1/α+10*σ)*(4*σ*t-2)) = (α-2*s)*(1+10*α*σ)*(4*σ*t-2) := by
    field_simp
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hn ha0.le,hu,hm,mul_le_mul_of_nonneg_right h3 ht]

theorem integer_window (ha : 98/100 ≤ α) (ha' : α ≤ 102/100)
    (hp : 0 < σ) (hp' : σ ≤ 1/1000) (hs : 0 ≤ s) (hs' : s ≤ σ*(1+4*σ))
    (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ k ∈ S, w k ≤ 1/(4*σ*k-2))
    (hm : ∀ k ∈ S, 1 ≤ σ^2*k)
    (hb : ∀ k ∈ S, |B-α*k| ≤ 2*s*k) :
    ∑ k ∈ S, w k ≤ 1/α+10*σ := by
  have ha0 : 0 < α := by linarith
  by_cases h : S.Nonempty
  · let l := S.min' h
    let u := S.max' h
    have hl : l ∈ S := S.min'_mem h
    have hu : u ∈ S := S.max'_mem h
    have hl' := hm l hl
    have ht : 0 < 4*σ*l-2 := by
      have h4 := mul_le_mul_of_nonneg_right (show σ^2 ≤ σ by nlinarith) (Nat.cast_nonneg l)
      linarith
    have hi (k) (hk : k ∈ S) : l ≤ k := S.min'_le k hk
    have hj : S ⊆ Icc l u := fun k hk => mem_Icc.mpr ⟨hi k hk,S.le_max' k hk⟩
    have hh : S.card + l ≤ u+1 := by
      have hc := card_le_card hj
      rw [Nat.card_Icc] at hc
      have := hi u hu
      omega
    have hc : (S.card:ℝ) + l ≤ u+1 := by exact_mod_cast hh
    have h2 : s ≤ 2*σ := by nlinarith
    have hd : 0 ≤ α-2*s := by linarith
    have hn : (S.card:ℝ)*(α-2*s) ≤ 4*s*l+(α-2*s) := by
      linarith only [mul_le_mul_of_nonneg_right hc hd,
        (abs_le.mp (hb l hl)).2,(abs_le.mp (hb u hu)).1]
    apply le_trans _ (window_arithmetic ha ha' hp hp' hs hs' (Nat.cast_nonneg l) hl' hn)
    rw [div_eq_mul_one_div,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun k hk => (hw k hk).trans
      (one_div_le_one_div_of_le ht (sub_le_sub (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hi k hk) (by positivity)) le_rfl))
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
  positivity

end RandomTree.Shear
