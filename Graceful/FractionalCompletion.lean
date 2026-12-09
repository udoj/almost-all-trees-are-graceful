import Graceful.Edited

/-! One draw controls every subsequent choice of an edited set.
The existence of the interval weights and the path lists is separated
from the probability estimate. -/
noncomputable section
namespace RandomTree.Placement
open Finset Function Slot Fractional Colour Real
open scoped Classical
variable {N K : ℕ} {q ε ξ : ℝ} {V U : Finset (Slot N)} {u v : Triple N → ℝ}

def finalCap (q ε ξ : ℝ) := 8*(pathCap q ε ξ+5/(density5 q*ξ))
def testScale (q ε ξ : ℝ) := ε^2/(20*pathCap q ε ξ)
def trialMax (q ε ξ : ℝ) (N : ℕ) := 4*pathCap q ε ξ/(N:ℝ)^2

theorem finalCap_pos (hq : 0 < q) (he : 0 < ε) (hx : 0 < ξ) :
    0 < finalCap q ε ξ := by
  have := pathCap_pos hq he hx
  have := density_pos hq
  unfold finalCap
  positivity

theorem testScale_pos (hq : 0 < q) (he : 0 < ε) (hx : 0 < ξ) :
    0 < testScale q ε ξ := by
  have := pathCap_pos hq he hx
  unfold testScale
  positivity

theorem trialMax_pos (hq : 0 < q) (he : 0 < ε) (hx : 0 < ξ) (hn : 0 < N) :
    0 < trialMax q ε ξ N := by
  have := pathCap_pos hq he hx
  unfold trialMax
  positivity

theorem trial_tol (hq : 0 < q) (he : 0 < ε) (hx : 0 < ξ) (hn : 0 < N) :
    testScale q ε ξ * N^2 * trialMax q ε ξ N = ε^2/5 := by
  have h := pathCap_pos hq he hx
  unfold trialMax testScale
  field_simp
  ring

theorem IntegerPlan.trial_bound (a : IntegerPlan N K ε ξ V u v) (hq : 0 < q) (z : Triple N) :
    |adjusted q (scaleW ε) (u+v) z| ≤ trialMax q ε ξ N := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast a.hn
  have hb := pathCap_pos hq a.marg.he a.hx
  have hm := a.marg.hm
  refine (a.bound hq z).trans ?_
  unfold trialMax
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) N)
      (by linarith : (N:ℝ) ≤ 2*((N:ℝ)-1)) 2) hb.le]

def CompleteLists (K : ℕ) (q ε ξ : ℝ) (V : Finset (Slot N)) (x : Draw N → Hue) :=
  ∀ U : Finset (Slot N), Nonempty (Edited x K q (density5 q) ε ξ V U) →
    ∀ r, (∀ j, profile U j = quota r j) →
      ∃ w ∈ box ↥(paths U) (finalCap q ε ξ / N^2), loads (incidence U) w = 1

theorem IntegerPlan.simultaneous (a : IntegerPlan N K ε ξ V u v) (hq : 0 < q)
    (hp : 3*q < 1) (he : ε ≤ accuracy q) :
    prob (product fun _ => law q hq hp.le) (fun x => ¬CompleteLists K q ε ξ V x) ≤
      20*(N:ℝ)*exp (-(testScale q ε ξ)^2*N/1024) := by
  have hn : 0 < N := Nat.zero_lt_of_lt a.hn
  have h := local_loads hn _ (actual_law hq hp).1 (trialMax_pos hq a.marg.he a.hx hn)
    (a.trial_bound hq) (testScale_pos hq a.marg.he a.hx).le
  rw [trial_tol hq a.marg.he a.hx hn] at h
  apply le_trans _ h
  unfold prob
  apply mono
  intro x
  have hh : LocalLoads (law q hq hp.le) (adjusted q (scaleW ε) (u+v)) (ε^2/5) x →
      CompleteLists K q ε ξ V x := by
    rintro hl U ⟨d⟩ r hr
    exact (d.counts a hq hp.le he le_rfl).perfect hl hr
  split
  next h' => rw [if_pos (mt hh h')]
  split <;> norm_num

end RandomTree.Placement
