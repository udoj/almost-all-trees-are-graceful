import Graceful.FlatBounds
import Graceful.Interval

/-! After accounting for the flat component, only the localized weights
of (5) are needed. No localized weight has to be bounded away from zero. -/
noncomputable section
namespace RandomTree.Screen
open Finset Function Slot Placement Filter SimpleGraph
open scoped Classical Topology
variable {N K : ℕ} {ε ξ q : ℝ} {v : Triple N → ℝ}

theorem raw_add (u v : Triple N → ℝ) (i : Slot N) :
    raw (u+v) i = raw u i + raw v i := by
  unfold raw
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  split <;> simp [add_mul]

structure Sheared (N K : ℕ) (ε : ℝ) (v : Triple N → ℝ) : Prop where
  nn : ∀ z, 0 ≤ v z
  support : ∀ z, v z ≠ 0 → good3 K z.2.1 z.1 z.2.2
  localPart : Localized K 1 ε v
  mass : ((N:ℝ)-1)*(1-90*ε^2) ≤ ∑ z, v z
  first : ∀ i, raw v (parent i) ≤ 1+60*ε^2
  other : ∀ i, raw v (pos i) ≤ 2+60*ε^2
  up : ∀ d, 1 ≤ d → d ≤ N-1-K → raw v (diff d) ≤ 2+ε-linear N d ε+60*ε^2
  down : ∀ d, 1 ≤ d → d ≤ N-1-K → 9*(N-1) < 10*d →
    2+ε-linear N d ε-60*ε^2 ≤ raw v (diff d)

theorem Sheared.combine (s : Sheared N K ε v) (h : FlatRange N K ε) (hx : 0 < ξ)
    (hc : ξ*((N:ℝ)-1) ≤ K) :
    IntegerPlan N K ε ξ (domain N K) (flat K ε) v := by
  have hf (z : Triple N) (hz : flat K ε z ≠ 0) : good3 K z.2.1 z.1 z.2.2 := by
    by_contra hh
    exact hz (by simp [flat,hh])
  have hn : (2:ℝ) ≤ N := by exact_mod_cast h.hn
  have hm : 0 < (N:ℝ)-1 := by linarith
  refine {
    hn := h.hn, hk := Nat.le_trans (by decide) h.hk, hx := hx, cut := hc
    marg := ⟨hm,h.he,h.tiny,h.size,?_,fun z => add_nonneg (flat_nn h.he z) (s.nn z),?_,?_⟩
    top := ?_
    lower := fun z h1 h2 => (h.lower z h1 h2).trans (le_add_of_nonneg_right (s.nn z))
    activeU := fun z hz => domain_live ((cube_iff z).mp (hf z hz)).2
    activeV := fun z hz => domain_live ((cube_iff z).mp (s.support z hz)).2
    flat := h.bound, localPart := s.localPart }
  · intro z hz
    apply (cube_iff z).mp
    by_cases hh : v z = 0
    · exact hf z (by simpa [hh] using hz)
    exact s.support z hh
  · simp only [Pi.add_apply,sum_add_distrib,base]
    linarith only [s.mass,h.mass,show 0 ≤ ((N:ℝ)-1)*ε^2 by positivity]
  · intro i hi
    rw [raw_add]
    cases i with
    | parent i =>
      simp only [mult,base];linarith only [flat_parent K h.he i,s.first i,sq_nonneg ε]
    | pos i =>
      simp only [mult,base];linarith only [flat_position K h.he i,s.other i,sq_nonneg ε]
    | diff d =>
      obtain ⟨hd,hk⟩ := diff_domain.mp hi
      simp only [mult,base]
      linarith only [(h.edge hd hk).2,s.up d hd hk,sq_nonneg ε]
  intro i hi hh
  rw [raw_add]
  cases i with
  | parent _ | pos _ => contradiction
  | diff d =>
    obtain ⟨hd,hk⟩ := diff_domain.mp hi
    unfold base
    linarith only [(h.edge hd hk).1,s.down d hd hk hh,sq_nonneg ε]

theorem flat_range (he : 0 < ε) (he' : ε ≤ 1/100) (hx : 0 < ξ) (hx' : ξ ≤ ε^2/4) :
    ∀ᶠ N : ℕ in atTop, FlatRange N (cutoff N ξ) ε := by
  have hn := (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h1 := (hn.const_mul_atTop hx).eventually (eventually_ge_atTop (2+ξ))
  have h2 := (hn.const_mul_atTop he).eventually (eventually_ge_atTop 14)
  filter_upwards [h1,h2,eventually_ge_atTop 2] with n h1' h2' hn'
  have hh : (2:ℝ) ≤ n := by exact_mod_cast hn'
  have hp : 0 ≤ ξ*((n:ℝ)-1) := mul_nonneg hx.le (by linarith)
  have hu : (cutoff n ξ:ℝ) < ξ*((n:ℝ)-1)+1 := Nat.ceil_lt_add_one hp
  have hl : (2:ℝ) ≤ cutoff n ξ := by
    change 2+ξ ≤ ξ*n at h1'
    exact le_trans (by linarith : (2:ℝ) ≤ ξ*((n:ℝ)-1)) (Nat.le_ceil _)
  have ha : 4*ξ ≤ ε := by nlinarith only [he,he',hx']
  change (14:ℝ) ≤ ε*n at h2'
  exact ⟨hn',by exact_mod_cast hl,by
    linarith only [hx,hu,h2',mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n)],he,he'⟩

def MovingWeights : Prop :=
  ∀ q : ℝ, 0 < q → q < 1/100 → ∀ ξ, RangeOK q ξ →
    ∀ᶠ N : ℕ in atTop, ∃ v, Sheared N (cutoff N ξ) (accuracy q) v

theorem MovingWeights.interval (h : MovingWeights) : IntervalWeights := by
  intro q hq ht ξ hx
  have he := accuracy_pos hq
  have hq' := density_small hq (by linarith)
  have hh : accuracy q ≤ 1/100 := by
    unfold accuracy
    linarith only [pow_le_one₀ (Placement.density_pos hq).le hq' (n:=4)]
  filter_upwards [flat_range he hh hx.1 hx.2.1,h q hq ht ξ hx] with n hn hv
  obtain ⟨v,hv⟩ := hv
  exact ⟨_,_,hv.combine hn hx.1 (Nat.le_ceil _)⟩

end RandomTree.Screen
