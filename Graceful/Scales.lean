import Graceful.ReserveLemma

/-! Constants for the reserve theorem. Choose the thinning probability
before the minimum relative offset. Only the error, the omission rate
and the tolerance for the last matching need depend on the offset. -/
noncomputable section
namespace RandomTree.Reserve
open Finset Placement Slot Colour Filter
open scoped Classical Topology
variable {p : Law Hue} {q γ a ξ σ μ : ℝ} {N : ℕ}

def rate (q : ℝ) := q^5/2000

structure Share (q γ a : ℝ) : Prop where
  pos : 0 < a
  bound : 4*a ≤ 1
  budget : 48050*a ≤ rate q/2
  small : 48050*a < γ

structure Scale (p : Law Hue) (q γ a ξ μ σ : ℝ) : Prop where
  pos : 0 < σ
  size : σ ≤ a
  groups : 8*σ ≤ γ*a
  paths : 8*σ ≤ μ*a^5
  count : 0 < μ
  total : 5*μ ≤ rate q/4
  local_cost : 10*μ+σ ≤ (p.mass 1)^2*ξ/2

theorem small_share (hq : 0 < q) (hg : 0 < γ) {b : ℝ} (hb : 0 < b) :
    ∃ a, a < b ∧ Share q γ a := by
  have hv : 0 < rate q := by unfold rate;positivity
  obtain ⟨a,ha,ha'⟩ := exists_between (show 0 < min b (min (1/4) (min (rate q/96100)
      (γ/48050))) by positivity)
  simp only [lt_min_iff] at ha'
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ha'
  exact ⟨a,h₁,ha,by linarith,by linarith,by linarith⟩

theorem Share.scales (h : Share q γ a) (hp : 0 < p.mass 1) (hx : 0 < ξ)
    {b : ℝ} (hb : 0 < b) : ∃ μ σ, σ < b ∧ Scale p q γ a ξ μ σ := by
  have ha := h.pos
  have hg : 0 < γ := lt_trans (by positivity) h.small
  have hv : 0 < rate q := by linarith only [ha,h.budget]
  obtain ⟨m,hm,hm'⟩ := exists_between (show 0 < min (rate q/20) ((p.mass 1)^2*ξ/40) by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hm'
  obtain ⟨s,hs,hs'⟩ := exists_between (show 0 < min b (min a (min (γ*a/8)
      (min (m*a^5/8) ((p.mass 1)^2*ξ/4)))) by positivity)
  simp only [lt_min_iff] at hs'
  obtain ⟨h₃,h₄,h₅,h₆,h₇⟩ := hs'
  exact ⟨m,s,h₃,hs,h₄.le,by linarith only [h₅],by linarith only [h₆],hm,
    by linarith only [h₁],by linarith only [h₂,h₇]⟩

structure Large (q σ : ℝ) (J N : ℕ) : Prop where
  hn : 0 < N
  floor : 4 ≤ σ*N
  room : 16 ≤ rate q*N
  tail : (8+2*(J:ℝ))*N*errorProb N (σ*N) < 1

theorem large (hq : 0 < q) (hs : 0 < σ) (J : ℕ) : ∀ᶠ N : ℕ in atTop, Large q σ J N := by
  have hv : 0 < rate q := by unfold rate;positivity
  have h₁ : Tendsto (fun N : ℕ => σ*N) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hs
  have h₂ : Tendsto (fun N : ℕ => rate q*N) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hv
  have ht := (tendsto_order.mp (thinning_limit hs (8+2*J))).2 1 zero_lt_one
  filter_upwards [eventually_ge_atTop 1,h₁.eventually (eventually_ge_atTop 4),
    h₂.eventually (eventually_ge_atTop 16),ht] with n hn h₁' h₂' ht'
  exact ⟨hn,h₁',h₂',ht'⟩

theorem floor_rate (q : ℝ) (N : ℕ) : rate q*N < (allowance q N:ℝ)+1 := by
  rw [rate,div_mul_eq_mul_div]
  exact Nat.lt_floor_add_one _

theorem Scale.rounding (h : Scale p q γ a ξ μ σ) (ha : Share q γ a)
    {J : ℕ} (hl : Large q σ J N) :
    5*(⌊σ*N⌋₊:ℝ) + σ*N ≤ (⌊μ*N⌋₊:ℝ)*a^5 ∧
    44*(σ/100)*N ≤ 5*(⌊σ*N⌋₊:ℝ) := by
  have hs := h.pos
  have hn : (0:ℝ) ≤ N := by positivity
  have he := Nat.floor_le (show 0 ≤ σ*N by positivity)
  have hm := Nat.lt_floor_add_one (μ*N)
  have hp := ha.pos
  have hu : a^5 ≤ 1 := pow_le_one₀ hp.le (by linarith only [ha.bound])
  constructor
  · linarith only [hl.floor,he,mul_le_mul_of_nonneg_right h.paths hn,hu,
      mul_le_mul_of_nonneg_right hm.le (pow_nonneg hp.le 5)]
  linarith only [hl.floor,Nat.lt_floor_add_one (σ*N)]

end RandomTree.Reserve
