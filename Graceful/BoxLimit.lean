import Graceful.BoxPlan

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
open Rounding Restricted Filter Real
variable {ε A u : ℝ} {c L : ℕ}

theorem large_eventually (hq : 0 < q) (hA : 0 ≤ A) (he : 0 < ε) (L c : ℕ) :
    ∀ᶠ m : ℕ in atTop, Large m L c q A ε := by
  let D := noise L q A
  let t := ε^2*4/(2*D^2)
  have hD : 0 < D := by unfold D noise enlarged pairs;positivity
  have ht : 0 < t := by unfold t;positivity
  let r := Fintype.card (Tests c)
  let T := threshold r ((L+1:ℕ):ℝ) D ((L+1:ℕ):ℝ) ε
  have hn : Tendsto (fun m : ℕ => ((m+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 (fun b =>
      (eventually_ge_atTop b).mono fun x hx => show b ≤ x+1 by omega))
  have hu := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (hn.const_mul_atTop ht)).const_mul ((9+(r:ℝ))*2/t)
  rw [mul_zero] at hu
  filter_upwards [hn.eventually (eventually_ge_atTop T),
    (tendsto_order.mp hu).2 (1/4) (by norm_num)] with m hm ho
  let N := ((m+1:ℕ):ℝ)
  have h1 : 1 ≤ N := by unfold N;exact_mod_cast Nat.succ_pos m
  refine ⟨hm.trans (show N ≤ scale m by change N ≤ 4*N;linarith),?_⟩
  have hr : (Fintype.card (Resource (m+1)):ℝ)*Fintype.card Hue + r ≤ (9+(r:ℝ))*N := by
    simp only [Resource,Draw,Hue,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    unfold N at *
    push_cast at *
    linarith only [le_mul_of_one_le_right (Nat.cast_nonneg r) h1]
  have heq : -(ε^2)*scale m/(2*D^2) = -(t*N) := by unfold scale t N;ring
  change _ * 2 * exp (-(ε^2)*scale m/(2*D^2)) ≤ _
  rw [heq]
  simp only [comp_apply,pow_one] at ho
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (by norm_num : (0:ℝ) ≤ 2))
    (exp_pos (-(t*N))).le).trans (le_trans (le_of_eq ?_) ho.le)
  change _ = (9+(r:ℝ))*2/t*(t*N*exp (-(t*N)))
  field_simp
  ring

theorem uniform_grid (hx : 0 < ξ) : ∃ c : ℕ, ∀ m, m ≤ c*cutoff (m+1) ξ := by
  obtain ⟨c,hc⟩ := exists_nat_gt (1/ξ)
  have hh := (div_lt_iff₀ hx).mp hc
  refine ⟨c,fun m => ?_⟩
  have hj : ξ*m ≤ cutoff (m+1) ξ := by simpa [cutoff] using Nat.le_ceil (ξ*(m:ℝ))
  have hh' := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg c)
  rw [← mul_assoc] at hh'
  exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg m) hh.le).trans hh'

variable {G : SimpleGraph (V m)} {z : V m} {Λ : Layout G z k r s b K t}
    {W : FixedPart Λ n} {I : Type} [Fintype I] {a : ℝ} {L : ℕ}

end RandomTree.Supply.Box
