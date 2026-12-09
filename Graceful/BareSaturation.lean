import Graceful.BareRatio

/-! A uniform linear estimate for the increase in the sum over all branch multisets. -/
noncomputable section
namespace RandomTree.Shapes.Species
open Finset
open scoped Classical
variable {T : Type} (S : Species T) {r t : ℝ}

private theorem delta_step (hr : 0 < r) (hr' : r ≤ 1/2)
    (hs : Summable (fun x => r ^ S.size x)) (hm : (∑' x, r ^ S.size x) ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1/10) (n : ℕ) :
    S.bareDelta r t (n+1) ≤ Real.exp (S.bareDelta r t n + 13*t)-1-r*S.bareDelta r t n := by
  let B := ∑ x ∈ S.box (n+1), r ^ S.size x
  let M := ∑ x ∈ S.box (n+1), multW (fun y => r ^ S.size y) (S.kids x)
  let W := ∑ x ∈ S.box (n+1), multW (S.wt r (1+t) S.bare) (S.kids x)
  let D := S.bareDelta r t n
  have hB : B ≤ 1 := (hs.sum_le_tsum _ (fun x _ => pow_nonneg hr.le _)).trans hm
  have he : B = r * M := by
    unfold B M
    rw [mul_sum]
    exact sum_congr rfl fun x _ => S.root_weight r x
  have hd : S.bareDelta r t (n+1) =
      (1+t)*(r*(W-M)) - r*(1+t)*D + t*B := by
    have he' : (∑ x ∈ S.box (n+1), S.wt r (1+t) S.bare x) + r*(1+t)*D =
        r*(1+t)*W := S.bare_sum _ _ n
    rw [bareDelta,sum_sub_distrib]
    change (∑ x ∈ S.box (n+1), S.wt r (1+t) S.bare x) - B = _
    rw [he]
    linarith only [he']
  have h₁ : r*(W-M) ≤ Real.exp (D+12*t)-1 := S.bare_ratio hr hr' hs hm ht ht' n
  have h₂ : r*D ≤ r*(1+t)*D := by
    have hD : 0 ≤ D := S.bareDelta_nonneg hr ht n
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hr.le (by linarith only [ht])) hD
  have h₃ : (1+t)*Real.exp (D+12*t) ≤ Real.exp (D+13*t) := by
    rw [show D+13*t = t+(D+12*t) by ring,Real.exp_add t (D+12*t)]
    exact mul_le_mul_of_nonneg_right (show 1+t ≤ Real.exp t by rw [add_comm];exact Real.add_one_le_exp _) (Real.exp_nonneg _)
  rw [hd]
  change _ ≤ Real.exp (D+13*t)-1-r*D
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1+t),
    mul_le_mul_of_nonneg_left hB ht]

private theorem exp_near {u : ℝ} (hr' : r ≤ 1/2)
    (hu : 0 ≤ u) (hu' : u ≤ r/4) : Real.exp u ≤ 1+(1+r/2)*u := by
  have he := Real.add_one_le_exp (-u)
  have he' := mul_le_mul_of_nonneg_left he (Real.exp_nonneg u)
  rw [Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos u).ne'] at he'
  have hh : (1+r/2)*u ≤ r/2 := by
    have h := mul_le_mul_of_nonneg_right (show 1+r/2 ≤ 2 by linarith only [hr']) hu
    linarith only [h,hu']
  apply le_of_mul_le_mul_right _ (show 0 < -u+1 by linarith only [hu',hr'])
  linarith only [he',mul_le_mul_of_nonneg_right hh hu]

/-- The change in the total weight is at most twice the bound for
the increment at a root which is allowed to stop. -/
theorem marked_bound {η : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2)
    (hs : Summable (fun x => r ^ S.size x)) (hm : (∑' x, r ^ S.size x) ≤ 1)
    (he : 0 < η) (he' : η ≤ r/10) (ht : 0 ≤ t) (ht' : 100*t ≤ r*η) :
    Summable (S.wt r (1+t) (S.liftCount S.bare)) ∧
    (∑' x, S.wt r (1+t) (S.liftCount S.bare) x) ≤ (∑' x, r ^ S.size x) + 2*η := by
  have h₀ : t ≤ 1/10 := by nlinarith only [ht',hr',he',mul_le_mul_of_nonneg_right hr' he.le]
  have bound (n : ℕ) : S.bareDelta r t n ≤ η := by
    induction n with
    | zero =>
      have h : S.box 0 = ∅ := eq_empty_iff_forall_not_mem.mpr fun x hx =>
        (not_le_of_gt (S.pos x)) (S.mem_box.mp hx)
      simpa only [bareDelta,h,sum_empty] using he.le
    | succ n ih =>
      apply (S.delta_step hr hr' hs hm ht h₀ n).trans
      have hD := S.bareDelta_nonneg hr ht n
      have h₁ : S.bareDelta r t n + 13*t ≤ r/4 := by
        linarith only [ht',ih,he',hr,mul_le_mul_of_nonneg_right hr' he.le]
      have h₂ := exp_near hr' (by positivity) h₁
      have h₃ := mul_le_mul_of_nonneg_right (show 1+r/2 ≤ 2 by linarith only [hr']) ht
      have h₄ := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1-r/2 by linarith only [hr'])
      linarith only [h₂,h₃,h₄,ht',ht]
  let F := S.wt r (1+t) (S.liftCount S.bare)
  have hF : ∀ x, 0 ≤ F x := S.wt_nonneg hr (by linarith only [ht]) _
  have hall (A : Finset T) : ∑ x ∈ A, F x ≤ (∑' x, r ^ S.size x) + 2*η := by
    let n := A.sup S.size
    have hA : A ⊆ S.box (n+1) := fun _ hi => S.mem_box.mpr (Nat.le_succ_of_le (le_sup hi))
    apply (sum_le_sum_of_subset_of_nonneg hA (fun x _ _ => hF x)).trans
    have hh := bound (n+1)
    rw [bareDelta,sum_sub_distrib] at hh
    have hR := hs.sum_le_tsum (S.box (n+1)) fun x _ => pow_nonneg hr.le (S.size x)
    have hz : r*(1+t) ≤ 1 := (perturbed_radius hr hr' ht h₀).1.trans (by norm_num)
    have heq : (∑ x ∈ S.box (n+1), F x) =
        (∑ x ∈ S.box (n+1), S.wt r (1+t) S.bare x) + r*(1+t)*S.bareDelta r t n := by
      rw [bareDelta,S.bare_sum,mul_sum]
      exact sum_congr rfl fun x _ => S.wt_lift _ _ _ _
    linarith only [heq,hR,hh,mul_le_mul hz (bound n) (S.bareDelta_nonneg hr ht n) zero_le_one]
  have hf := summable_of_sum_le hF hall
  exact ⟨hf,le_of_tendsto hf.hasSum (Filter.Eventually.of_forall hall)⟩

end RandomTree.Shapes.Species
