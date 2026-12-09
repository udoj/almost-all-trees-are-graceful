import Graceful.RateCost

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
open Filter
variable {A α β γ ε σ : ℝ} {M D T : ℕ}

variable (R : Rates d q σ β ξ α δ γ ε M t)
    (B : Rounded (t:=t) m d r n D j q σ ξ α δ γ)

theorem Space.bound (S : Space m n D j b M) : 50*j ≤ b := by
  apply le_trans _ S.largest
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))

include R B in
theorem Rates.limits (hq : 0 < q) (hp : 3*q < 1) (hs : q < 1/100)
    (hc : CutBound q (law q hq hp.le) k K d) :
    Limits m n j D r ((m+1)/d) t d (law q hq hp.le) q (3/γ) (δ*orderR m) ε := by
  have S := R.space B
  have hN := (order_pos m).le
  have hj := S.bound.trans S.size
  have hr := S.room
  have hn := S.many
  have hl := mul_le_mul_of_nonneg_left B.left (tol_pos hq).le
  have hqj : 5000*(n:ℝ) ≤ tol q*j := by
    linarith only [hl,B.low,mul_le_mul_of_nonneg_right R.aq hN]
  have hn' : (999:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : 1 ≤ tol q*j/100 := by linarith only [hqj,hn']
  refine ⟨hq,by linarith only [hs],law_lower hq hp hs,R.ep,R.es,R.atoms B,by omega,by omega,
    by omega,by omega,?_,?_,?_,?_,?_,R.divide,
    (mul_le_mul_of_nonneg_right R.ds hN).trans B.share,R.expense B,B.free hc hq⟩
  · push_cast;linarith only [hqj,hn']
  · change |(r:ℝ)-orderR m*q| ≤ _
    exact abs_le.mpr ⟨by linarith only [h₀,B.hi],by linarith only [h₀,B.lo]⟩
  · change 2*(r:ℝ) ≤ orderR m*(2*q)+_
    linarith only [h₀,B.lo]
  · linarith only [hl,mul_le_mul_of_nonneg_right R.dq hN]
  exact R.pair_room B

end RandomTree.Supply.Box
