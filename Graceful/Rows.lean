import Graceful.Offset

/-! A sufficient condition using the two rows of (5). All requirements
refer to the same finite weight function. -/
noncomputable section
namespace RandomTree.Screen
open Finset Function Slot Placement Filter SimpleGraph
open scoped Classical Topology
variable {N K : ℕ} {ε : ℝ} {v : Triple N → ℝ}

structure Rows (N K : ℕ) (ε : ℝ) (v : Triple N → ℝ) : Prop where
  nn : ∀ z, 0 ≤ v z
  support : ∀ z, v z ≠ 0 → good3 K z.2.1 z.1 z.2.2
  localPart : Localized K 1 ε v
  mass : ((N:ℝ)-1)*(1-90*ε^2) ≤ ∑ z, v z
  labels : ∀ i : Fin N, ∃ z ∈ Set.Icc (0:ℝ) 1,
    Shear.RoleLoad ε 0 z (raw v (parent i)) ∧
    ∃ a b, raw v (pos i) ≤ a+b ∧ Shear.RoleLoad ε (-2*ε) z a ∧ Shear.RoleLoad ε (2*ε) z b
  lengths : ∀ d, 1 ≤ d → d ≤ N-1-K → ∃ (b l w : ℕ) (M : ℝ),
    M+(K:ℝ)+1 = N ∧ (w:ℝ)+d = M ∧ Shear.Cell b l w M (ε^6) ∧
    |raw v (diff d)-Shear.deposited b l w M ε| ≤ 10*ε^6

theorem Rows.sheared (s : Rows N K ε v) (h : FlatRange N K ε) : Sheared N K ε v := by
  refine ⟨s.nn,s.support,s.localPart,s.mass,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨z,hz,hp,_⟩ := s.labels i
    have ht := hp.bound h.he h.tiny hz (by rw [abs_zero];have := h.he;positivity)
    linarith only [ht,mul_le_mul_of_nonneg_right h.tiny (sq_nonneg ε),sq_nonneg ε]
  · intro i
    obtain ⟨z,hz,_,a,b,hs,ha,hb⟩ := s.labels i
    have ht := Shear.positions_bound ha hb h.he h.tiny hz
    linarith only [hs,ht,sq_nonneg ε]
  · intro d hd hk
    obtain ⟨b,l,w,M,he,hw,hc,hy⟩ := s.lengths d hd hk
    exact (difference_bounds h he hw hc hy).1
  intro d hd hk
  obtain ⟨b,l,w,M,he,hw,hc,hy⟩ := s.lengths d hd hk
  exact (difference_bounds h he hw hc hy).2

def JointRows : Prop :=
  ∀ q : ℝ, 0 < q → q < 1/100 → ∀ ξ, RangeOK q ξ →
    ∀ᶠ N : ℕ in atTop, ∃ v, Rows N (cutoff N ξ) (accuracy q) v

theorem JointRows.moving (h : JointRows) : MovingWeights := by
  intro q hq ht ξ hx
  have hq' := density_small hq (by linarith)
  have hh : accuracy q ≤ 1/100 := by
    unfold accuracy
    linarith only [pow_le_one₀ (Placement.density_pos hq).le hq' (n:=4)]
  filter_upwards [flat_range (accuracy_pos hq) hh hx.1 hx.2.1,h q hq ht ξ hx] with n hn hv
  obtain ⟨v,hs⟩ := hv
  exact ⟨v,hs.sheared hn⟩

end RandomTree.Screen
