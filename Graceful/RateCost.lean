import Graceful.RateSpace

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
open Filter
variable {A α β γ ε σ : ℝ} {M D T : ℕ}

variable (R : Rates d q σ β ξ α δ γ ε M t)
    (B : Rounded (t:=t) m d r n D j q σ ξ α δ γ)

include R B

theorem Rates.atoms : orderR m * (3/D) ≤ 3/γ := by
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr (by have := B.width.big;omega)
  rw [← mul_div_assoc,div_le_div_iff₀ hd R.gp]
  linarith only [B.atom]

theorem Rates.expense : waste m t D ε ≤ δ*orderR m := by
  have hN := (order_pos m).le
  have hf : Family.loss m (widthR t) (3/D) ≤ 2*(widthR t:ℝ)^3*(3/γ) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (R.atoms B)
      (show (0:ℝ) ≤ 2*(widthR t:ℝ)^3 by positivity))
    unfold Family.loss orderR
    ring
  have hs : scale m = 4*orderR m := rfl
  unfold waste need
  rw [hs]
  linarith only [hf,B.cost,B.narrow,mul_le_mul_of_nonneg_right R.ed hN,
    mul_le_mul_of_nonneg_right R.gs hN,mul_nonneg R.dp.le hN]

theorem Rates.pair_room : 9*(δ*orderR m) ≤ (2*q)^2*(((4+28*n)/840:ℕ):ℝ) := by
  have hN := (order_pos m).le
  have hn : n ≤ 60*((4+28*n)/840) := by have := B.many;omega
  have hn' : (n:ℝ) ≤ 60*(((4+28*n)/840:ℕ):ℝ) := by exact_mod_cast hn
  have hh : α*orderR m ≤ 120*(((4+28*n)/840:ℕ):ℝ) := by linarith only [hn',B.high]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg q),
    mul_le_mul_of_nonneg_right R.da hN,mul_nonneg R.dp.le hN]

omit B in
theorem Rates.divide : (((m+1)/(t+1):ℕ):ℝ) ≤ δ*orderR m := by
  have hp : 0 < (((t+1):ℕ):ℝ) := by positivity
  apply le_of_mul_le_mul_right _ hp
  linarith only [(order_div m (t+1) (by omega)).1,
    mul_le_mul_of_nonneg_right R.dt (order_pos m).le]

omit R in
theorem Rounded.free (hc : CutBound q p k K d) (hq : 0 < q) :
    (m+1)/d ≤ r := by
  have hN := (order_pos m).le
  have h : (((m+1)/d:ℕ):ℝ) ≤ q*orderR m := by
    linarith only [mul_le_mul_of_nonneg_left (order_div m d hc.pos).1 hq.le,
      mul_le_mul_of_nonneg_right hc.share (Nat.cast_nonneg (α:=ℝ) ((m+1)/d))]
  have hh : (((m+1)/d:ℕ):ℝ) < (r:ℝ)+1 := h.trans_lt B.hi
  have hl : (m+1)/d < r+1 := by exact_mod_cast hh
  omega

end RandomTree.Supply.Box
