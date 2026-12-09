import Graceful.RateFloor

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
open Filter
variable {A α β γ ε σ : ℝ} {M D T : ℕ}

variable (R : Rates d q σ β ξ α δ γ ε M t)
    (B : Rounded (t:=t) m d r n D j q σ ξ α δ γ)

structure Space (m n D j b M : ℕ) : Prop where
  many : 999 ≤ n
  width : Width D
  room : 5000*n ≤ j
  thin : 5*D ≤ j
  largest : 50*(2^M*j) ≤ b
  size : b ≤ m+1

include R B in
theorem Rates.space : Space m n D j ((m+1)/d) M := by
  have hN := (order_pos m).le
  refine ⟨B.many,B.width,?_,?_,?_,Nat.div_le_self _ _⟩
  · have h : 5000*(n:ℝ) ≤ j := by
      linarith only [mul_le_mul_of_nonneg_right R.ax hN,B.left,B.low]
    exact_mod_cast h
  · have h : 5*(D:ℝ) ≤ j := by
      linarith only [mul_le_mul_of_nonneg_right R.gx hN,B.left,B.narrow]
    exact_mod_cast h
  have h : 50*((2:ℝ)^M*(j:ℝ)) ≤ (((m+1)/d:ℕ):ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right R.sx hN,B.share,
      mul_le_mul_of_nonneg_left B.right (show (0:ℝ) ≤ 2^M by positivity)]
  exact_mod_cast h

def stepAt (j : ℕ) (i : Fin M) := 2^(i.val+1)*j

theorem step_size (S : Space m n D j b M) (i : Fin M) :
    2*j ≤ stepAt j i ∧ 50*stepAt j i ≤ b := by
  constructor
  · apply Nat.mul_le_mul_right
    exact Nat.le_self_pow (by omega) _
  apply le_trans _ S.largest
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right (by decide) i.isLt

theorem step_sep (j : ℕ) (i l : Fin M) (h : i < l) : 2*stepAt j i ≤ stepAt j l := by
  unfold stepAt
  rw [← Nat.mul_assoc,← pow_succ']
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h)

def Space.levels (S : Space m n D j b M) (h : 0 < M) : Levels m D (4+28*n) j M where
  num := h
  T := stepAt j
  geom := by
    intro i
    obtain ⟨hl,hr⟩ := step_size S i
    have := S.room
    have := S.many
    have := S.size
    exact ⟨S.width,by omega,S.thin,hl,by omega⟩
  sep := step_sep j

include R B in
theorem Rates.slack (hs : q < 1/100) (i : Fin M) :
    Slack m n D (stepAt j i) r ((m+1)/d) q β := by
  have S := R.space B
  obtain ⟨hl,hr⟩ := step_size S i
  have := S.thin
  have := S.room
  have := S.many
  refine ⟨B.bulk.trans B.share,R.bp.le,?_,by omega,by omega,B.lo,B.hi.le,hs,R.bs⟩
  linarith only [B.share,mul_le_mul_of_nonneg_right R.sb (order_pos m).le]

end RandomTree.Supply.Box
