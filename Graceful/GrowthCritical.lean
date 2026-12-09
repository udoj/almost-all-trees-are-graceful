import Graceful.GrowthGlue

/-! Exponential growth without a singularity analysis. Partial sums of
tree weights have a largest common argument at which they are at most
one. Beyond that point a finite set of trees has weight greater than
one. Grafting then propagates a uniform lower bound to every order. -/
noncomputable section
namespace RandomTree.Shapes.Species
open Finset Filter
open scoped Classical Topology

variable {T : Type} (S : Species T)

theorem graft_propagate {w : ℝ} (hw : 0 < w) (A : Finset T)
    (hA : 1 < ∑ x ∈ A, w^S.size x) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c ≤ ((S.level n).card : ℝ) * w^n := by
  let D := 2*A.sup S.size
  let c := (min w 1)^D
  have hc : 0 < c := pow_pos (lt_min hw zero_lt_one) _
  refine ⟨c,hc,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n ≤ D
    · have hp := pow_le_pow_of_le_one (le_min hw.le zero_le_one) (min_le_right w 1) h
      apply hp.trans
      apply (pow_le_pow_left₀ (le_min hw.le zero_le_one) (min_le_left w 1) n).trans
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast S.inhabited_level n hn)
    have hg := Nat.cast_le (α:=ℝ) |>.mpr (S.graft_lower A (lt_of_not_ge h))
    push_cast at hg
    apply le_trans _ (mul_le_mul_of_nonneg_right hg (pow_pos hw n).le)
    apply (le_mul_of_one_le_right hc.le hA.le).trans
    rw [mul_sum,sum_mul]
    refine sum_le_sum ?_
    intro x hx
    have hs : S.size x ≤ A.sup S.size := le_sup hx
    have hs' := S.pos x
    unfold D at h
    have ht := ih (n-S.size x) (by omega) (by omega)
    have hm := mul_le_mul_of_nonneg_right ht (pow_pos hw (S.size x)).le
    rwa [mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : S.size x ≤ n)] at hm

theorem graft_growth {w z : ℝ} (hw : 0 < w) (hwz : w < z)
    (A : Finset T) (hA : 1 < ∑ x ∈ A, w^S.size x) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ ((S.level n).card : ℝ) * z^n := by
  obtain ⟨c,hc,hl⟩ := S.graft_propagate hw A hA
  have hq : 1 < z/w := (one_lt_div hw).mpr hwz
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hq).const_mul_atTop hc
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop 1)] with n hn h
  refine h.trans ((mul_le_mul_of_nonneg_right (hl n hn) (by positivity : 0 ≤ (z/w)^n)).trans ?_)
  rw [mul_assoc,← mul_pow,mul_div_cancel₀ _ hw.ne']

theorem half_weight {r : ℝ} (hr : 0 < r)
    (hs : Summable (fun x : T => r ^ S.size x))
    (h : (∑' x : T, r ^ S.size x) ≤ 1) : r ≤ 1/2 := by
  let f (x : T) := S.root {x}
  have h₁ : Function.Injective f := by
    intro x y he
    have he' := congrArg S.kids he
    simpa [f] using he'
  let F (x : T) := r ^ S.size x
  have hp : ∀ A : Finset T, r + r*(∑ x ∈ A, F x) ≤ ∑' x : T, F x := by
    intro A
    have hn : S.root 0 ∉ A.image f := by
      intro hh
      obtain ⟨x,_,hx⟩ := mem_image.mp hh
      have he := congrArg S.kids hx
      simp [f] at he
    apply le_trans _ (hs.sum_le_tsum (insert (S.root 0) (A.image f)) (fun i _ => by positivity))
    rw [sum_insert hn, sum_image h₁.injOn]
    simp [F,f,S.root_size,pow_succ,mul_sum,mul_comm]
  have hlim : Tendsto (fun A : Finset T => ∑ x ∈ A, F x) atTop (𝓝 (∑' x, F x)) := hs.hasSum
  have he := le_of_tendsto (tendsto_const_nhds.add (hlim.const_mul r)) (Eventually.of_forall hp)
  change (∑' x, F x) ≤ 1 at h
  have h₀ : 0 ≤ ∑' x, F x := tsum_nonneg fun x => pow_nonneg hr.le _
  have hr' : r ≤ 1 := by linarith only [he,h,mul_nonneg hr.le h₀]
  nlinarith only [he,mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr h)]

theorem critical :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧ Summable (fun x : T => r ^ S.size x) ∧
      (∑' x : T, r ^ S.size x) ≤ 1 ∧
      ∀ z : ℝ, r < z → ∀ᶠ n : ℕ in atTop, 1 ≤ ((S.level n).card : ℝ) * z^n := by
  let U := {z : ℝ | ∀ A : Finset T, (∑ x ∈ A, z ^ S.size x) ≤ 1}
  have hclosed : IsClosed U := by
    unfold U
    rw [Set.setOf_forall]
    exact isClosed_iInter fun A => isClosed_le
      (continuous_finset_sum A fun x _ => continuous_id.pow _) continuous_const
  have hsmall : (1/4:ℝ) ∈ U := by
    intro A
    have ha : A ⊆ S.box (A.sup S.size) := fun x hx => S.mem_box.mpr (le_sup hx)
    exact (sum_le_sum_of_subset_of_nonneg ha (by intros;positivity)).trans
      ((S.box_quarter _).trans (by norm_num))
  have hbound : BddAbove U := by
    refine ⟨1,?_⟩
    intro z hz
    simpa [S.root_size] using hz {S.root 0}
  let r := sSup U
  have hr : 0 < r := (by norm_num : (0:ℝ) < 1/4).trans_le (le_csSup hbound hsmall)
  have hr' : r ∈ U := hclosed.csSup_mem ⟨_,hsmall⟩ hbound
  have hs : Summable (fun x : T => r ^ S.size x) :=
    summable_of_sum_le (fun x => pow_nonneg hr.le _) hr'
  have hsum := hs.tsum_le_of_sum_le (a₂:=1) hr'
  refine ⟨r,hr,S.half_weight hr hs hsum,hs,hsum,?_⟩
  intro z hz
  obtain ⟨w,h₁,h₂⟩ := exists_between hz
  have he : ∃ A : Finset T, 1 < ∑ x ∈ A, w ^ S.size x := by
    by_contra! h
    exact not_le_of_gt h₁ (le_csSup hbound (show w ∈ U from h))
  obtain ⟨A,hA⟩ := he
  exact S.graft_growth (hr.trans h₁) h₂ A hA

end RandomTree.Shapes.Species
