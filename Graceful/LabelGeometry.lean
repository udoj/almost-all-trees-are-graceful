import Graceful.RawHits

noncomputable section
namespace RandomTree.Joint
open Finset Function Screen Placement Slot
open scoped Classical
variable {K M i w j : ℕ} {e : ℝ} {t o : Bool}

variable {r : Face} {u : Fin (K+M+1)}

def reaches (K M : ℕ) (e : ℝ) (t : Bool) (r : Face) (u : Fin (K+M+1)) (i : ℕ) :=
  ∃ w j o, Sample K M e t i w j ∧ pick r (path K M i w j o) = u

def point (K M : ℕ) (u : Fin (K+M+1)) := max ((2*(dep u:ℝ)-K)/M) 0

def ceilingAt (e : ℝ) (r : Face) (z : ℝ) (t : Bool) :=
  if t then (1+tilt e r)*max (Shear.affine (tilt e r) z) 0 else min z (1-4*e)

variable (a : Params K M e)
include a

theorem Params.unit (u : Fin (K+M+1)) : point K M u ∈ Set.Icc (0:ℝ) 1 := by
  have hd : 2 * dep u ≤ K+M := by unfold dep; omega
  refine ⟨le_max_right _ _,max_le ((div_le_iff₀ a.mpos).mpr ?_) zero_le_one⟩
  linarith only [show 2*(dep u:ℝ) ≤ K+M by exact_mod_cast hd]

theorem Params.slope (t : Bool) (r : Face) : 98/100 ≤ Joint.slope e t r := by
  cases r <;> cases t <;> simp only [Joint.slope,tilt,Bool.false_eq_true,if_false,if_true] <;>
    linarith only [a.small,a.pos]

theorem Params.hits (h : reaches K M e t r u i) :
    |2*(dep u:ℝ) - K - Joint.slope e t r*i| ≤ 2*(e^3*(1+4*e^3))*((K:ℝ)+i) := by
  obtain ⟨w,j,o,s,rfl⟩ := h
  rw [(a.valid s).depth_pick]
  exact a.axis_bound s r

theorem Params.scaled (h : reaches K M e t r u i) :
    |point K M u - Joint.slope e t r*((i:ℝ)/M)| ≤ 5*e^3 := by
  have he := a.pos
  have hm := a.mpos
  have ha : 0 < Joint.slope e t r := by linarith only [a.slope t r]
  have hu : (K:ℝ)+i ≤ 2*M := by
    obtain ⟨w,j,o,s,_⟩ := h
    linarith only [a.le,Nat.cast_lt (α:=ℝ) |>.mpr (a.active s.active)]
  have hh : 2*(e^3*(1+4*e^3))*((K:ℝ)+i) ≤ 5*e^3*M := by
    have hx : 2*(e^3*(1+4*e^3)) ≤ (5/2)*e^3 := by
      linarith only [mul_le_mul_of_nonneg_left a.sigma (pow_nonneg he.le 3),pow_nonneg he.le 3]
    linarith only [mul_le_mul hx hu (by positivity) (by positivity)]
  have hv : |(2*(dep u:ℝ)-K)/M - Joint.slope e t r*((i:ℝ)/M)| ≤ 5*e^3 := by
    rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos hm,div_le_iff₀ hm]
    exact (a.hits h).trans hh
  obtain ⟨h1,h2⟩ := abs_le.mp hv
  rw [point,abs_le]
  have hl : 0 ≤ Joint.slope e t r*((i:ℝ)/M) := by positivity
  rcases le_total ((2*(dep u:ℝ)-K)/M) 0 with hn|hn
  · rw [max_eq_right hn]
    constructor <;> linarith only [hn,h1,h2,hl,pow_nonneg he.le 3]
  rw [max_eq_left hn]
  exact ⟨h1,h2⟩

theorem Params.clipped (h : reaches K M e t r u i) :
    weight M e t i ≤ ceilingAt e r (point K M u) t + 6*e^3 := by
  have hh := a.scaled h
  obtain ⟨w,j,o,s,_⟩ := h
  have hn := s.active
  have he := a.pos
  cases t
  · simp only [Joint.slope,Bool.false_eq_true,if_false,one_mul] at hh
    change Shear.stationary e (i/M) ≤ min (point K M u) (1-4*e) + 6*e^3
    have hl := (abs_le.mp hh).1
    unfold Shear.stationary
    split
    · rw [← min_add_add_right]
      exact le_min (by linarith only [hl,min_le_left ((i:ℝ)/M) (1-4*e),pow_nonneg he.le 3])
        (by linarith only [min_le_right ((i:ℝ)/M) (1-4*e),pow_nonneg he.le 3])
    change Shear.stationary e (i/M) ≠ 0 at hn
    exact (hn (if_neg (by assumption))).elim
  have ha := a.slope true r
  simp only [Joint.slope,if_true] at ha hh
  have hp : 0 < 1+tilt e r := by linarith
  let z := point K M u
  have hm : 1 - (i:ℝ)/M ≤ (1+tilt e r)*Shear.affine (tilt e r) z + 6*e^3 := by
    apply le_of_mul_le_mul_left _ hp
    have hx : (1+tilt e r)*((1+tilt e r)*Shear.affine (tilt e r) z) = 1+tilt e r-z := by
      unfold Shear.affine
      field_simp
      ring
    have hl : z-(1+tilt e r)*((i:ℝ)/M) ≤ 5*e^3 := (abs_le.mp hh).2
    linarith only [hl,hx,mul_le_mul_of_nonneg_right ha (pow_nonneg he.le 3),pow_nonneg he.le 3]
  change Shear.moving e M i ≤ (1+tilt e r)*max (Shear.affine (tilt e r) z) 0 + 6*e^3
  unfold Shear.moving
  split
  · exact hm.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp.le) le_rfl)
  positivity

end RandomTree.Joint

