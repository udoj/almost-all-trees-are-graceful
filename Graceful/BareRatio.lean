import Graceful.BareGap
import Graceful.BareEstimate

/-! Compare the first-order change in a multiset product with the
difference of the two finite tree sums. -/
noncomputable section
namespace RandomTree.Shapes.Species
open Finset
open scoped Classical
variable {T : Type} (S : Species T) {r t d P : ℝ}

theorem ratio_gap {w v : T → ℝ} (hr : 0 ≤ r)
    (hv : ∀ x, 0 ≤ v x) (hle : ∀ x, v x ≤ w x) (hu : ∀ x, w x < 1) (n : ℕ)
    (hb : r*(∏ x ∈ S.box n, (1-v x)⁻¹) ≤ P)
    (hd : 0 ≤ d) (hδ : (∑ x ∈ S.box n, (w x-v x)/(1-w x)) ≤ d) :
    r * ((∑ x ∈ S.box (n+1), multW w (S.kids x)) -
      (∑ x ∈ S.box (n+1), multW v (S.kids x))) ≤ P * (Real.exp d-1) := by
  have hv' : ∀ x, v x < 1 := fun x => (hle x).trans_lt (hu x)
  have h := (product_ratio hu hv' (S.box n)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hδ)
      (prod_nonneg (fun x _ => inv_nonneg.mpr (sub_nonneg.mpr (hv' x).le))))
  have h₂ : 0 ≤ Real.exp d-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hd)
  refine (mul_le_mul_of_nonneg_left
    ((S.box_gap hv hle hu n).trans (sub_le_sub h le_rfl)) hr).trans ?_
  rw [← mul_sub_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb h₂

def bareDelta (r t : ℝ) (n : ℕ) :=
  ∑ x ∈ S.box n, (S.wt r (1+t) S.bare x - r ^ S.size x)

theorem bareDelta_nonneg (hr : 0 < r) (ht : 0 ≤ t) (n : ℕ) : 0 ≤ S.bareDelta r t n :=
  sum_nonneg fun x _ => sub_nonneg.mpr (S.bareWeight_ge hr (by linarith only [ht]) x)

theorem bare_ratio (hr : 0 < r) (hr' : r ≤ 1/2)
    (hs : Summable (fun x => r ^ S.size x)) (hm : (∑' x, r ^ S.size x) ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1/10) (n : ℕ) :
    r * ((∑ x ∈ S.box (n+1), multW (S.wt r (1+t) S.bare) (S.kids x)) -
      (∑ x ∈ S.box (n+1), multW (fun y => r ^ S.size y) (S.kids x))) ≤
        Real.exp (S.bareDelta r t n + 12*t)-1 := by
  have hr1 : r < 1 := by linarith only [hr']
  have h1 : 1 ≤ 1+t := by linarith only [ht]
  have hz : r*(1+t) < 1 := lt_of_le_of_lt (perturbed_radius hr hr' ht ht').1 (by norm_num)
  have hu (x : T) : S.wt r (1+t) S.bare x < 1 :=
    (S.wt_bound hr h1 S.bare_le x).trans_lt (pow_lt_one₀ (by positivity) hz (S.pos x).ne')
  refine le_trans (S.ratio_gap hr.le (fun x => pow_nonneg hr.le (S.size x))
    (S.bareWeight_ge hr h1) hu n ((S.box_lower hr hr1 hs n).trans hm)
    (add_nonneg (S.bareDelta_nonneg hr ht n) (show 0 ≤ 12*t by positivity)) ?_) (by rw [one_mul])
  have h₁ := sum_le_sum (s:=S.box n) (fun x _ =>
    ratio_error hr hr' ht ht' (S.pos x)
      ((pow_nonneg hr.le _).trans (S.bareWeight_ge hr h1 x)) (S.wt_bound hr h1 S.bare_le x))
  rw [sum_add_distrib, ← Finset.mul_sum] at h₁
  have h₂ := (hs.sum_le_tsum (S.box n) (fun x _ => pow_nonneg hr.le _)).trans hm
  exact h₁.trans (add_le_add le_rfl (mul_le_of_le_one_right (by positivity : 0 ≤ 12*t) h₂))

end RandomTree.Shapes.Species
