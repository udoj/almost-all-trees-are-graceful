import Graceful.RateChoice

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
open Filter
variable {A α β γ ε σ : ℝ} {M D T : ℕ}

structure Rounded (m d r n D j : ℕ) (q σ ξ α δ γ : ℝ) : Prop where
  size : 1 ≤ m
  big : d ≤ m+1
  bulk : 10 ≤ σ*orderR m
  share : σ*orderR m ≤ (((m+1)/d:ℕ):ℝ)
  lo : (r:ℝ) ≤ q*orderR m
  hi : q*orderR m < r+1
  many : 999 ≤ n
  low : (n:ℝ) ≤ α*orderR m
  high : α*orderR m ≤ 2*n
  width : Width D
  atom : γ*orderR m ≤ D
  narrow : (D:ℝ) ≤ 21*γ*orderR m
  left : ξ*orderR m ≤ 2*j
  right : (j:ℝ) ≤ 2*ξ*orderR m
  cost : δ*orderR m ≥ 8*(widthR t:ℝ)^3*(3/γ)

theorem Rates.rounded (R : Rates d q σ β ξ α δ γ ε M t) (hd : 0 < d) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∃ r n D, Rounded (t:=t) m d r n D (cutoff (m+1) ξ) q σ ξ α δ γ := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop d, eventually_scaled R.sp 10,
    eventually_scaled R.ap 1000, eventually_scaled R.gp 10, eventually_scaled R.xp 1,
    eventually_scaled R.dp (8*(widthR t:ℝ)^3*(3/γ))] with m hm hmd hs ha hg hx he
  let n := ⌊α*orderR m⌋₊
  let l := ⌊γ*orderR m⌋₊
  have hN := order_pos m
  have hn : α*orderR m < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hl : γ*orderR m < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have h₁ : 999 ≤ (n:ℝ) := by linarith only [hn,ha]
  have h₂ : 9 ≤ (l:ℝ) := by linarith only [hl,hg]
  have h₃ : 9 ≤ l := by exact_mod_cast h₂
  have h₄ : (l:ℝ) ≤ γ*orderR m := Nat.floor_le (mul_nonneg R.gp.le hN.le)
  have hj : cutoff (m+1) ξ = ⌈ξ*(m:ℝ)⌉₊ := by simp [cutoff]
  rw [hj]
  refine ⟨⌊q*orderR m⌋₊,n,21*l,hm,by omega,hs,?_,Nat.floor_le (mul_nonneg hq.le hN.le),
    Nat.lt_floor_add_one _,by exact_mod_cast h₁,Nat.floor_le (mul_nonneg R.ap.le hN.le),
    by linarith only [ha,hn],⟨by omega,by simp⟩,?_,?_,?_,?_,he⟩
  · have hdp : (0:ℝ) < d := by exact_mod_cast hd
    have ha' : σ*orderR m*d = orderR m/2 := by rw [mul_right_comm,R.sd];ring
    apply le_of_mul_le_mul_right _ hdp
    linarith only [ha',(order_div m d hd).2,mul_le_mul_of_nonneg_right hs hdp.le]
  · rw [Nat.cast_mul, Nat.cast_ofNat];linarith only [hl,hg]
  · rw [Nat.cast_mul, Nat.cast_ofNat];linarith only [h₄]
  · have hmm : (1:ℝ) ≤ m := by exact_mod_cast hm
    rw [order_eq]
    linarith only [mul_le_mul_of_nonneg_left hmm R.xp.le,Nat.le_ceil (ξ*(m:ℝ))]
  have hl' := Nat.ceil_lt_add_one (mul_nonneg R.xp.le (Nat.cast_nonneg (α:=ℝ) m))
  rw [order_eq] at hx ⊢
  linarith only [hx,hl',R.xp]

end RandomTree.Supply.Box
