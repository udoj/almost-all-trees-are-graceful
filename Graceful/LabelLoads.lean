import Graceful.Window

/-! The reflected label marginals. The two contributions are indexed by
their offsets and are allowed to have different supports. -/
noncomputable section
namespace RandomTree.Shear
open Finset
open scoped Classical
variable {σ α c B ε z t : ℝ}

def Row (σ α c value : ℝ) : Prop :=
  ∃ (S : Finset ℕ) (B : ℝ) (p f : ℕ → ℝ),
    value ≤ ∑ k ∈ S, f k*p k ∧
    ∀ k ∈ S, 1 ≤ σ^2*k ∧ |B-α*k| ≤ 2*(σ*(1+4*σ))*k ∧
      0 ≤ p k ∧ p k ≤ 1/(4*σ*k-2) ∧ f k ≤ c+6*σ

theorem row_bound {v : ℝ} (h : Row σ α c v)
    (ha : 98/100 ≤ α) (ha' : α ≤ 102/100) (hp : 0 < σ) (hp' : σ ≤ 1/1000)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    v ≤ c/α + 20*σ := by
  obtain ⟨S,B,p,f,hv,h⟩ := h
  have ha0 : 0 < α := by linarith
  have hu := integer_window ha ha' hp hp' (by positivity : 0 ≤ σ*(1+4*σ)) le_rfl S p
    (fun k hk => (h k hk).2.2.2.1) (fun k hk => (h k hk).1)
    (fun k hk => (h k hk).2.1)
  have ht : 1/α ≤ 11/10 := (div_le_iff₀ ha0).mpr (by linarith)
  refine hv.trans ?_
  calc
    _ ≤ ∑ k ∈ S, (c+6*σ)*p k :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (h k hk).2.2.2.2 (h k hk).2.2.1
    _ = (c+6*σ)*∑ k ∈ S, p k := (mul_sum _ _ _).symm
    _ ≤ (c+6*σ)*(1/α+10*σ) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ _ := by
      rw [show c/α = c*(1/α) by ring]
      linarith only [mul_le_mul_of_nonneg_left ht hp.le,mul_le_mul_of_nonneg_right hc' hp.le,
        mul_le_mul_of_nonneg_left hp' hp.le,hp]

def RoleLoad (ε t z value : ℝ) : Prop :=
  ∃ v w, value ≤ v+w ∧ Row (ε^3) 1 (min z (1-4*ε)) v ∧
    Row (ε^3) (1+t) ((1+t)*max (affine t z) 0) w

theorem RoleLoad.bound {v : ℝ} (h : RoleLoad ε t z v)
    (he : 0 < ε) (he' : ε ≤ 1/100) (hz : z ∈ Set.Icc (0:ℝ) 1) (ht : |t| ≤ 2*ε) :
    v ≤ 1+t*(2*z-1)+16*ε^2+40*ε^3 := by
  have hp : 0 < ε^3 := by positivity
  have hp' : ε^3 ≤ 1/1000 := by
    exact (pow_le_pow_left₀ he.le he' 3).trans (by norm_num)
  have ha : 98/100 ≤ 1+t := by linarith only [he',(abs_le.mp ht).1]
  have ha' : 1+t ≤ 102/100 := by linarith only [he',(abs_le.mp ht).2]
  have hap : 0 < 1+t := by linarith
  have hm : (1+t)*max (affine t z) 0 ≤ 1 := by
    rw [mul_max_of_nonneg _ _ hap.le,mul_zero]
    apply max_le _ zero_le_one
    have hh : (1+t)*affine t z = (1+t-z)/(1+t) := by
      unfold affine
      field_simp
      ring
    rw [hh,div_le_iff₀ hap]
    linarith only [hz.1]
  obtain ⟨a,b,hv,hu,hw⟩ := h
  have h1 := row_bound hu (by norm_num) (by norm_num) hp hp'
    (le_min hz.1 (by linarith)) ((min_le_left _ _).trans hz.2)
  have h2 := row_bound hw ha ha' hp hp' (mul_nonneg hap.le (le_max_right _ _)) hm
  rw [mul_div_cancel_left₀ _ hap.ne'] at h2
  rw [div_one] at h1
  have h3 := envelope_upper (h:=ε) ⟨he.le,by linarith⟩ hz ht
  linarith only [hv,h1,h2,h3]

theorem positions_bound {v w : ℝ} (ha : RoleLoad ε (-2*ε) z v)
    (hb : RoleLoad ε (2*ε) z w) (he : 0 < ε) (he' : ε ≤ 1/100) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    v+w ≤ 2+33*ε^2 := by
  have h1 := ha.bound he he' hz (by rw [neg_mul,abs_neg,abs_of_pos (by positivity)])
  have h2 := hb.bound he he' hz (by rw [abs_of_pos (by positivity)])
  linarith only [h1,h2,mul_le_mul_of_nonneg_right he' (sq_nonneg ε),sq_nonneg ε]

end RandomTree.Shear
