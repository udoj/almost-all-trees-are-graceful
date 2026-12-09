import Graceful.FromNumbers

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}

open Filter
variable {A α β γ ε σ : ℝ} {M : ℕ}

structure Rates (d : ℕ) (q σ β ξ α δ γ ε : ℝ) (M t : ℕ) : Prop where
  sp : 0 < σ
  sd : σ*d = 1/2
  bp : 0 < β
  bs : β ≤ 1/100
  sb : 4*β ≤ σ
  bm : 1 ≤ β*M
  mp : 0 < M
  xp : 0 < ξ
  xs : ξ < tol q
  sx : 100*(2:ℝ)^M*ξ ≤ σ
  ap : 0 < α
  ax : 10000*α ≤ ξ
  aq : 10000*α ≤ tol q*ξ
  dp : 0 < δ
  ds : δ ≤ σ
  dq : 2000*δ ≤ tol q*ξ
  da : 100000*δ ≤ q^2*α
  tp : d ≤ t+1
  dt : 1 ≤ δ*(t+1:ℕ)
  gp : 0 < γ
  gs : 20000*γ ≤ δ
  gx : 210*γ ≤ ξ
  ep : 0 < ε
  es : ε ≤ 1
  ed : 100*ε ≤ δ

theorem choose_rates (hd : 0 < d) (hq : 0 < q) :
    ∃ σ β ξ α δ γ ε M t, Rates d q σ β ξ α δ γ ε M t := by
  let σ : ℝ := 1/(2*d)
  have hs : 0 < σ := by unfold σ;positivity
  have hsd : σ*d = 1/2 := by unfold σ;field_simp;ring
  have hl := tol_pos hq
  let β := min (σ/4) (1/100)
  have hb : 0 < β := by unfold β;positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (1/β)
  have hm : 0 < M := by
    exact_mod_cast (show (0:ℝ) < M from (by positivity : 0 < 1/β).trans hM)
  have hbm : 1 ≤ β*M := by rw [mul_comm];exact ((div_lt_iff₀ hb).mp hM).le
  let ξ := min (tol q/2) (σ/(100*(2:ℝ)^M))
  have hx : 0 < ξ := by unfold ξ;positivity
  have hxs : ξ < tol q := (min_le_left _ _).trans_lt (by linarith only [hl])
  have hsx : 100*(2:ℝ)^M*ξ ≤ σ := by
    rw [mul_comm];exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let α := min (ξ/10000) (tol q*ξ/10000)
  have ha : 0 < α := by unfold α;positivity
  have hax : 10000*α ≤ ξ := by rw [mul_comm];exact (le_div_iff₀ (by norm_num)).mp (min_le_left _ _)
  have haq : 10000*α ≤ tol q*ξ := by rw [mul_comm];exact (le_div_iff₀ (by norm_num)).mp (min_le_right _ _)
  let δ := min σ (min (tol q*ξ/2000) (q^2*α/100000))
  have hδ : 0 < δ := by unfold δ;positivity
  have h₁ : δ ≤ tol q*ξ/2000 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : δ ≤ q^2*α/100000 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨u,hu⟩ := exists_nat_gt (1/δ)
  let t := u+d
  have h₃ : 1 ≤ δ*(t+1:ℕ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hδ).mp hu).le.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by unfold t;omega)) hδ.le)
  let γ := min (δ/20000) (ξ/210)
  let ε := min (δ/100) 1
  refine ⟨σ,β,ξ,α,δ,γ,ε,M,t,hs,hsd,hb,min_le_right _ _,?_,hbm,hm,hx,hxs,hsx,
    ha,hax,haq,hδ,min_le_left _ _,?_,?_,by unfold t;omega,h₃,by unfold γ;positivity,
    ?_,?_,by unfold ε;positivity,min_le_right _ _,?_⟩
  · rw [mul_comm];exact (le_div_iff₀ (by norm_num)).mp (min_le_left _ _)
  · linarith only [h₁]
  · linarith only [h₂]
  · rw [mul_comm];exact (le_div_iff₀ (by norm_num)).mp (min_le_left _ _)
  · rw [mul_comm];exact (le_div_iff₀ (by norm_num)).mp (min_le_right _ _)
  rw [mul_comm];exact (le_div_iff₀ (by norm_num)).mp (min_le_left _ _)

theorem eventually_scaled {y : ℝ} (hy : 0 < y) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, C ≤ y*orderR m := by
  obtain ⟨u,hu⟩ := exists_nat_gt (C/y)
  filter_upwards [eventually_ge_atTop u] with m hm
  rw [mul_comm]
  exact ((div_lt_iff₀ hy).mp hu).le.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by omega : u ≤ m+1)) hy.le)

theorem order_pos (m) : 0 < orderR m := by unfold orderR;positivity

theorem order_eq (m) : orderR m = m+1 := by simp [orderR]

theorem order_div (m d : ℕ) (hd : 0 < d) :
    ((((m+1)/d:ℕ):ℝ))*d ≤ orderR m ∧ orderR m < ((((m+1)/d:ℕ):ℝ)+1)*d := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self (m+1) d
  exact_mod_cast (show m+1 < ((m+1)/d+1)*d by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm _ d]
    have := Nat.mod_lt (m+1) hd
    have := Nat.mod_add_div (m+1) d
    omega)

end RandomTree.Supply.Box
