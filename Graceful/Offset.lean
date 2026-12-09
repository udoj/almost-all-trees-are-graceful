import Graceful.Sheared
import Graceful.Deposition

noncomputable section
namespace RandomTree.Screen
open Finset Function Slot Placement Filter SimpleGraph
open scoped Classical Topology
variable {N K d w b l : ℕ} {ε M : ℝ}

theorem linear_adjustment (h : FlatRange N K ε) (hm : 0 < M)
    (he : M+(K:ℝ)+1 = N) (hw : (w:ℝ)+d = M) :
    0 ≤ linear N d ε - 2*ε*((w:ℝ)/M) ∧
    linear N d ε - 2*ε*((w:ℝ)/M) ≤ 2*ε^2 := by
  have hn : 0 < N := Nat.zero_lt_of_lt h.hn
  have hn' : 0 < (N:ℝ) := by positivity
  have hx : 0 ≤ (w:ℝ)/M := by positivity
  have ha : 0 ≤ ((N:ℝ)-d)/N - w/M := by
    rw [sub_nonneg,div_le_div_iff₀ hm hn']
    linarith only [congrArg (fun x : ℝ => x*w) he,
      congrArg (fun x : ℝ => x*M) hw,congrArg (fun x : ℝ => x*M) he,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (show 0 ≤ M-w by linarith),
      show 0 ≤ M-w by linarith]
  have hb : ((N:ℝ)-d)/N - w/M ≤ ε := by
    rw [sub_le_iff_le_add,div_le_iff₀ hn']
    have hu : (w:ℝ)/M*M = w := div_mul_cancel₀ _ hm.ne'
    have hv := mul_le_mul_of_nonneg_left (show M ≤ (N:ℝ) by linarith) hx
    linarith only [he,hw,hu,hv,h.small,Nat.cast_nonneg (α:=ℝ) K]
  have hx' := h.he
  unfold linear
  rw [mul_div_assoc,← mul_sub]
  exact ⟨mul_nonneg (by positivity) ha,by linarith only [mul_le_mul_of_nonneg_left hb hx'.le]⟩

theorem difference_bounds (h : FlatRange N K ε) (he : M+(K:ℝ)+1 = N)
    (hw : (w:ℝ)+d = M) (hc : Shear.Cell b l w M (ε^6))
    {y : ℝ} (hd : |y-Shear.deposited b l w M ε| ≤ 10*ε^6) :
    y ≤ 2+ε-linear N d ε+60*ε^2 ∧ (9*(N-1) < 10*d → 2+ε-linear N d ε-60*ε^2 ≤ y) := by
  have hm := hc.pos
  have hz : (w:ℝ)/M ≤ 1 := (div_le_iff₀ hm).mpr (by linarith)
  obtain ⟨ha,hb⟩ := linear_adjustment h hm he hw
  obtain ⟨hu,hl⟩ := hc.deposition h.he h.tiny hz
  have ht : ε^6 ≤ ε^2 := pow_le_pow_of_le_one h.he.le (h.tiny.trans (by norm_num)) (by decide)
  constructor
  · linarith only [hu,(abs_le.mp hd).2,hb,ht,sq_nonneg ε]
  intro htop
  have ht' : 9*((N:ℝ)-1) < 10*d := by
    have h' : (9:ℝ)*((N-1:ℕ):ℝ) < 10*d := by exact_mod_cast htop
    rw [Nat.cast_sub (by have := h.hn;omega),Nat.cast_one] at h'
    exact h'
  have hs : (w:ℝ)/M ≤ 1/4 := (div_le_iff₀ hm).mpr
    (by linarith only [ht',he,hw,hm,Nat.cast_nonneg (α:=ℝ) K])
  linarith only [hl hs,(abs_le.mp hd).1,ha,ht,sq_nonneg ε]

end RandomTree.Screen
