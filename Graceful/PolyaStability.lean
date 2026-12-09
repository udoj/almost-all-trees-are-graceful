import Graceful.PolyaIdentities

/-! A finite criterion for a strict bound on the sum over all branch
multisets. The condition is open under pointwise
variation of the weights. Both counting estimates use this condition. -/
noncomputable section
namespace RandomTree.Shapes.Species
open Finset Filter
open scoped Classical Topology
variable {T : Type} (S : Species T) {v w : T → ℝ} {c : ℝ}

theorem weighted_product_bound (hc : 0 < c) (hv : ∀ x, 0 ≤ v x) (hu : ∀ x, v x < 1)
    (hs : Summable (fun x => c * multW v (S.kids x))) (A : Finset T) :
    c * (∏ x ∈ A, (1-v x)⁻¹) ≤ ∑' x, c * multW v (S.kids x) := by
  rw [mul_comm, ← le_div_iff₀ hc]
  apply multW_lower hv hu
  intro F
  rw [le_div_iff₀ hc,mul_comm,mul_sum]
  have h := hs.sum_le_tsum (F.image S.kids.symm) fun x _ => mul_nonneg hc.le (multW_nonneg hv _)
  rw [sum_image (fun _ _ _ _ he => S.kids.symm.injective he)] at h
  simpa only [Equiv.apply_symm_apply] using h

def branchSum (c : ℝ) (w : T → ℝ) (n : ℕ) :=
  ∑ x ∈ S.box n, c * multW w (S.kids x)

def test (c : ℝ) (w : T → ℝ) (L : ℕ) :=
  c * (∏ x ∈ S.box L, (1-w x)⁻¹) * Real.exp ((1-S.branchSum c w L)/(1-c^L))

theorem test_exists (hc : 0 < c) (hc' : c < 1) (hv : ∀ x, 0 ≤ v x) (hv' : ∀ x, v x < 1)
    (hs : Summable (fun x => c * multW v (S.kids x)))
    (hB : (∑' x, c * multW v (S.kids x)) < 1) :
    ∃ L : ℕ, 0 < L ∧ S.branchSum c v L < 1 ∧ S.test c v L < 1 := by
  let B := ∑' x, c * multW v (S.kids x)
  have ht : Tendsto (S.branchSum c v) atTop (𝓝 B) := hs.hasSum.comp S.box_cofinal
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc'
  have hlim := (Real.continuous_exp.continuousAt.tendsto.comp
    ((ht.const_sub 1).div (hp.const_sub 1) (by norm_num))).const_mul B
  have hstrict : B * Real.exp ((1-B)/(1-0)) < 1 := by
    rw [sub_zero,div_one,← neg_sub B,Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
    simpa using Real.add_one_lt_exp (sub_ne_zero.mpr (show B < 1 from hB).ne)
  obtain ⟨L,hL,hm⟩ := ((eventually_gt_atTop 0).and ((tendsto_order.mp hlim).2 _ hstrict)).exists
  have ht₀ : S.test c v L < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (S.weighted_product_bound hc hv hv' hs (S.box L))
      (Real.exp_pos _).le) hm
  have hs₀ : S.branchSum c v L < 1 :=
    (hs.sum_le_tsum _ fun _ _ => mul_nonneg hc.le (multW_nonneg hv _)).trans_lt hB
  exact ⟨L,hL,hs₀,ht₀⟩

theorem finite_test (hc : 0 < c) (hc' : c < 1) (hw : ∀ x, 0 ≤ w x)
    (hwc : ∀ x, w x ≤ c ^ S.size x) (hwF : ∀ x, w x ≤ c * multW w (S.kids x)) :
    (Summable (fun x => c * multW w (S.kids x)) ∧ (∑' x, c * multW w (S.kids x)) < 1) ↔
      ∃ L : ℕ, 0 < L ∧ S.branchSum c w L < 1 ∧ S.test c w L < 1 := by
  let F := fun x => c * multW w (S.kids x)
  have hu : ∀ x, w x < 1 := fun x =>
    (hwc x).trans_lt (pow_lt_one₀ hc.le hc' (S.pos x).ne')
  constructor
  · exact fun h => S.test_exists hc hc' hw hu h.1 h.2
  rintro ⟨L,hL,hstart,hm⟩
  let M := max (S.branchSum c w L) (S.test c w L)
  have hM : M < 1 := max_lt hstart hm
  have hd := sub_pos.mpr (pow_lt_one₀ hc.le hc' hL.ne')
  have hF : ∀ x, 0 ≤ F x := fun x => mul_nonneg hc.le (multW_nonneg hw _)
  have bound (n : ℕ) (hn : L ≤ n) : S.branchSum c w n ≤ M := by
    induction n, hn using Nat.le_induction with
    | base => exact le_max_left _ _
    | succ n hn ih =>
      have hsub : S.box L ⊆ S.box n := fun _ h => S.mem_box.mpr ((S.mem_box.mp h).trans hn)
      have hr : (∑ x ∈ S.box n \ S.box L, w x/(1-w x)) ≤ (1-S.branchSum c w L)/(1-c^L) := by
        apply le_trans (b:=∑ x ∈ S.box n \ S.box L, F x/(1-c^L))
        · apply sum_le_sum
          intro x hx
          have hl : L ≤ S.size x := (lt_of_not_ge (mt S.mem_box.mpr (mem_sdiff.mp hx).2)).le
          have hle := (hwc x).trans (pow_le_pow_of_le_one hc.le hc'.le hl)
          exact (div_le_div_of_nonneg_right (hwF x) (sub_nonneg.mpr (hu x).le)).trans
            (div_le_div_of_nonneg_left (hF x) hd (sub_le_sub_left hle _))
        simp only [div_eq_mul_inv,← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hd.le)
        change _ ≤ 1 - ∑ x ∈ S.box L, F x
        rw [le_sub_iff_add_le,sum_sdiff hsub]
        exact ih.trans hM.le
      have hp := product_ratio hu (v:=fun _ => 0) (fun _ => zero_lt_one) (S.box n \ S.box L)
      simp only [sub_zero,inv_one,prod_const_one,one_mul] at hp
      apply le_trans _ (le_max_right _ _)
      unfold branchSum test
      rw [← mul_sum,mul_assoc c,mul_comm (∏ x ∈ S.box L, (1-w x)⁻¹)]
      apply mul_le_mul_of_nonneg_left _ hc.le
      apply (S.box_upper hw hu n).trans
      rw [← prod_sdiff hsub]
      exact mul_le_mul_of_nonneg_right (hp.trans (Real.exp_le_exp.mpr hr))
        (prod_nonneg fun x _ => inv_nonneg.mpr (sub_nonneg.mpr (hu x).le))
  have hall (A : Finset T) : ∑ x ∈ A, F x ≤ M := by
    obtain ⟨n,hn,hA⟩ := ((eventually_ge_atTop L).and
      (S.box_cofinal.eventually (eventually_ge_atTop A))).exists
    exact (sum_le_sum_of_subset_of_nonneg hA (fun x _ _ => hF x)).trans (bound n hn)
  have hs := summable_of_sum_le hF hall
  exact ⟨hs,(hs.tsum_le_of_sum_le hall).trans_lt hM⟩

private theorem multW_limit {ι : Type} {f : Filter ι} {u : ι → T → ℝ}
    (hu : ∀ x, Tendsto (fun i => u i x) f (𝓝 (v x))) (m : Multiset T) :
    Tendsto (fun i => multW (u i) m) f (𝓝 (multW v m)) := by
  induction m using Multiset.induction_on with
  | empty => simp [multW];exact tendsto_const_nhds
  | @cons x m ih =>
    simpa only [multW,Multiset.map_cons,Multiset.prod_cons] using (hu x).mul ih

/-- The same finite test works throughout a neighbourhood of the
reference weights. Only pointwise convergence is required. -/
theorem stability {ι : Type} {f : Filter ι} {u : ι → T → ℝ} {a : ι → ℝ}
    (hc : 0 < c) (hc' : c < 1) (hv : ∀ x, 0 ≤ v x) (hv' : ∀ x, v x < 1)
    (hs : Summable (fun x => c * multW v (S.kids x)))
    (hB : (∑' x, c * multW v (S.kids x)) < 1)
    (ha : Tendsto a f (𝓝 c)) (hu : ∀ x, Tendsto (fun i => u i x) f (𝓝 (v x))) :
    ∀ᶠ i in f, (∀ x, 0 ≤ u i x) → (∀ x, u i x ≤ (a i)^S.size x) →
      (∀ x, u i x ≤ a i * multW (u i) (S.kids x)) →
      Summable (u i) ∧ (∑' x, u i x) ≤ 1 := by
  obtain ⟨L,hL,hs₀,ht₀⟩ := S.test_exists hc hc' hv hv' hs hB
  have hS : Tendsto (fun i => S.branchSum (a i) (u i) L) f (𝓝 (S.branchSum c v L)) :=
    tendsto_finset_sum _ fun x _ => ha.mul (multW_limit hu (S.kids x))
  have hP : Tendsto (fun i => ∏ x ∈ S.box L, (1-u i x)⁻¹) f
      (𝓝 (∏ x ∈ S.box L, (1-v x)⁻¹)) :=
    tendsto_finset_prod _ fun x _ => ((hu x).const_sub 1).inv₀ (sub_pos.mpr (hv' x)).ne'
  have hT : Tendsto (fun i => S.test (a i) (u i) L) f (𝓝 (S.test c v L)) :=
    (ha.mul hP).mul (Real.continuous_exp.continuousAt.tendsto.comp
      ((hS.const_sub 1).div ((ha.pow L).const_sub 1) (sub_pos.mpr (pow_lt_one₀ hc.le hc' hL.ne')).ne'))
  filter_upwards [(tendsto_order.mp ha).1 _ hc,(tendsto_order.mp ha).2 _ hc',
    (tendsto_order.mp hS).2 _ hs₀,(tendsto_order.mp hT).2 _ ht₀] with i h₁ h₂ h₃ h₄
  intro hw hle hf
  obtain ⟨ht,ht'⟩ := (S.finite_test h₁ h₂ hw hle hf).mpr ⟨L,hL,h₃,h₄⟩
  have hs' := ht.of_nonneg_of_le hw hf
  exact ⟨hs',(hs'.tsum_le_tsum hf ht).trans ht'.le⟩

end RandomTree.Shapes.Species
