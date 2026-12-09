import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A finite minimum principle for growing matchings. No random process is
constructed. The rates are nonnegative multipliers of finite differences. -/
noncomputable section
namespace RandomTree.Rounding
open Finset Filter Real
open scoped Topology Classical
variable {E J : Type} [Fintype E] [DecidableEq E] [Fintype J]

abbrev Value (E : Type) := Finset E → ℝ → ℝ

def jump (x : E → ℝ) (M : Finset E) (t : ℝ) (F : Value E) :=
  ∑ e, x e * (F (insert e M) t - F M t)

def Drift (x : E → ℝ) (M : Finset E) (t : ℝ) (F : Value E) (b : ℝ) :=
  ∃ d, HasDerivAt (F M) d t ∧ d + jump x M t F ≤ b

variable {x : E → ℝ} {M : Finset E} {t b d : ℝ} {F G : Value E}

theorem Drift.mono (h : Drift x M t F b) (hle : b ≤ d) : Drift x M t F d := by
  obtain ⟨r,hr,hu⟩ := h
  exact ⟨r,hr,hu.trans hle⟩

theorem Drift.add (h : Drift x M t F b) (g : Drift x M t G d) :
    Drift x M t (fun S u => F S u + G S u) (b+d) := by
  obtain ⟨p,hp,h1⟩ := h
  obtain ⟨q,hq,h2⟩ := g
  refine ⟨p+q,hp.add hq,?_⟩
  simp only [jump,add_sub_add_comm,mul_add,sum_add_distrib] at *
  linarith

theorem Drift.scale (h : Drift x M t F b) {a : ℝ} (ha : 0 ≤ a) :
    Drift x M t (fun S u => a * F S u) (a*b) := by
  obtain ⟨p,hp,h1⟩ := h
  refine ⟨a*p,hp.const_mul a,?_⟩
  simp only [jump,← mul_sub,mul_left_comm _ a,← mul_sum,← mul_add] at *
  exact mul_le_mul_of_nonneg_left h1 ha

theorem drift_sum {f : J → Value E} {r : J → ℝ} (h : ∀ j, Drift x M t (f j) (r j)) :
    Drift x M t (fun S u => ∑ j, f j S u) (∑ j, r j) := by
  unfold Drift at h
  choose p hp hh using h
  refine ⟨∑ j, p j,HasDerivAt.sum (fun j _ => hp j),?_⟩
  have eq : jump x M t (fun S u => ∑ j, f j S u) = ∑ j, jump x M t (f j) := by
    simp only [jump,← sum_sub_distrib,mul_sum]
    rw [sum_comm]
  rw [eq,← sum_add_distrib]
  exact sum_le_sum (fun j _ => hh j)

theorem drift_square {a : E → ℝ} {r : ℝ} (h : HasDerivAt (F M) d t)
    (hx : ∀ e, x e ≠ 0 → F (insert e M) t - F M t = a e)
    (he : d + (∑ e, x e * a e) = r) :
    Drift x M t (fun S u => F S u ^ 2) (2 * F M t * r + ∑ e, x e * (a e)^2) := by
  refine ⟨2*F M t*d,?_,?_⟩
  · simp only [pow_two]
    convert h.mul h using 1
    ring
  have hu : jump x M t (fun S u => F S u ^ 2) =
      2 * F M t * (∑ e, x e * a e) + ∑ e, x e * (a e)^2 := by
    rw [jump,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases hc : x e = 0
    · simp [hc]
    rw [← hx e hc]
    ring
  rw [hu,← he]
  exact le_of_eq (by ring)

omit [Fintype E] [DecidableEq E] in
theorem right_min {g : ℝ → ℝ} {T : ℝ} (h : HasDerivAt g d t) (ht : 0 ≤ t) (hl : t < T)
    (hm : ∀ u ∈ Set.Icc (0:ℝ) T, g t ≤ g u) : 0 ≤ d := by
  refine ge_of_tendsto h.tendsto_slope_zero_right ?_
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr hl)] with z hz
  obtain ⟨ha,hb⟩ := hz
  exact mul_nonneg (inv_nonneg.mpr ha.le) (sub_nonneg.mpr
    (hm (t+z) ⟨by linarith,by linarith⟩))

theorem minimum_principle (S : Finset (Finset E)) (h0 : ∅ ∈ S)
    (X : Finset E → ℝ → E → ℝ) {T L C : ℝ} (hT : 0 ≤ T) (hL : 0 < L) (hc : 0 < C)
    (hinit : F ∅ 0 = 0)
    (hp : ∀ M ∈ S, ∀ t ∈ Set.Icc (0:ℝ) T, 0 ≤ F M t)
    (hstep : ∀ M ∈ S, ∀ t ∈ Set.Icc (0:ℝ) T, ∀ e, X M t e = 0 ∨
      0 < X M t e ∧ insert e M ∈ S)
    (hf : ∀ M ∈ S, ∀ t ∈ Set.Icc (0:ℝ) T, Drift (X M t) M t F (L*F M t + C)) :
    ∃ M ∈ S, F M T ≤ exp ((L+1)*T) * C := by
  let g := fun M t => exp (-((L+1)*t)) * (F M t + C)
  have hg (M : Finset E) (hM : M ∈ S) :
      ∃ t ∈ Set.Icc (0:ℝ) T, IsMinOn (g M) (Set.Icc 0 T) t := by
    apply isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT)
    intro t ht
    obtain ⟨p,hp',_⟩ := hf M hM t ht
    exact (ContinuousAt.mul (by fun_prop)
      (hp'.continuousAt.add continuousAt_const)).continuousWithinAt
  choose! m hm hmin using hg
  obtain ⟨M,hM,hu⟩ := exists_min_image S (fun M => g M (m M)) ⟨∅,h0⟩
  have best (R : Finset E) (hR : R ∈ S) (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) T) :
      g M (m M) ≤ g R v := (hu R hR).trans (hmin R hR hv)
  have ht := hm M hM
  have he : m M = T := by
    apply Classical.byContradiction; intro hne
    obtain ⟨d,hd,hd'⟩ := hf M hM (m M) ht
    have hnon : 0 ≤ jump (X M (m M)) M (m M) F := by
      apply sum_nonneg
      intro e _
      rcases hstep M hM (m M) ht e with hh|⟨hh,h'⟩
      · rw [hh,zero_mul]
      apply mul_nonneg hh.le
      have hl := best _ h' _ ht
      unfold g at hl
      exact sub_nonneg.mpr (le_of_add_le_add_right
        (le_of_mul_le_mul_left hl (exp_pos _)))
    have hdg : HasDerivAt (g M)
        (exp (-((L+1)*m M)) * (d - (L+1)*(F M (m M)+C))) (m M) := by
      have h₁ := (((hasDerivAt_id' (m M)).const_mul (L+1)).neg).exp
      convert h₁.mul (hd.add_const C) using 1
      ring
    have hd0 := right_min hdg ht.1 (lt_of_le_of_ne ht.2 hne) (best M hM)
    have hpos := nonneg_of_mul_nonneg_right hd0 (exp_pos _)
    nlinarith only [hpos,hd',hnon,hp M hM _ ht,mul_pos hL hc,hc]
  refine ⟨M,hM,?_⟩
  have hfin := best ∅ h0 0 ⟨le_rfl,hT⟩
  unfold g at hfin
  rw [he,hinit,mul_zero,neg_zero,exp_zero,one_mul,zero_add,exp_neg,
    inv_mul_le_iff₀ (exp_pos _)] at hfin
  exact (le_add_of_nonneg_right hc.le).trans hfin

end RandomTree.Rounding
