import Graceful.ScaleBlocks

noncomputable section
namespace RandomTree.Joint
open Finset Function Screen Placement
open scoped Classical
variable {K M i w j : ℕ} {e : ℝ} {t : Bool}

def centre (K : ℕ) (e : ℝ) (t : Bool) (i : ℕ) := ((K:ℝ)+i)/2-shift e t*i
def window (K : ℕ) (e : ℝ) (t : Bool) (i : ℕ) :=
  Ico ⌈centre K e t i-e^3*((K:ℝ)+i)⌉₊ ⌈centre K e t i+e^3*((K:ℝ)+i)⌉₊

variable (a : Params K M e)
include a
theorem Params.win (t : Bool) (i : ℕ) :
    let S := window K e t i
    0 < S.card ∧ 2*e^3*((K:ℝ)+i)-1 ≤ S.card ∧
      ∀ j ∈ S, |(j:ℝ)-centre K e t i| ≤ e^3*((K:ℝ)+i) := by
  have he := a.pos
  have ht := (a.shift_range t).2
  let c := centre K e t i
  let r := e^3*((K:ℝ)+i)
  have hr : 1 ≤ r := (a.larger i).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one he.le a.one (by decide)) (by positivity))
  have hp : 0 ≤ c-r := by
    unfold c r centre
    linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) i),
      mul_le_mul_of_nonneg_right a.sigma (show 0 ≤ (K:ℝ)+i by positivity),
      Nat.cast_nonneg (α:=ℝ) i,a.kpos]
  have hl : 2*r-1 ≤ ((window K e t i).card:ℝ) := by
    change _ ≤ ((Ico ⌈c-r⌉₊ ⌈c+r⌉₊).card:ℝ)
    rw [Nat.card_Ico,Nat.cast_sub (Nat.ceil_mono (by linarith : c-r ≤ c+r))]
    linarith only [Nat.ceil_lt_add_one hp,Nat.le_ceil (c+r)]
  refine ⟨Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by linarith) hl),by rw [mul_assoc 2]; exact hl,?_⟩
  intro j hj
  obtain ⟨h1,h2⟩ := mem_Ico.mp hj
  rw [abs_le]
  constructor <;> linarith only [Nat.ceil_le.mp h1,Nat.lt_ceil.mp h2]

theorem Params.nonnegative (t : Bool) (i : ℕ) : 0 ≤ weight M e t i := by
  have he := a.pos
  have h0 : 0 ≤ (i:ℝ)/M := by positivity
  cases t
  · simp only [weight,Bool.false_eq_true,if_false,Shear.still,Shear.stationary]
    split
    · exact le_min h0 (by linarith [a.small])
    exact le_rfl
  change 0 ≤ Shear.moving e M i
  unfold Shear.moving
  split <;> linarith

theorem Params.weight_sum (i : ℕ) : weight M e false i + weight M e true i ≤ 1 := by
  change Shear.stationary e (i/M) + Shear.moving e M i ≤ 1
  have hh := min_le_left ((i:ℝ)/M) (1-4*e)
  have hc := min_le_right ((i:ℝ)/M) (1-4*e)
  have hx : 0 ≤ (i:ℝ)/M := by positivity
  unfold Shear.stationary Shear.moving
  split <;> split <;> linarith only [hh,hc,hx,a.pos]

theorem Params.wle (t : Bool) (i : ℕ) : weight M e t i ≤ 1 := by
  cases t <;> linarith only [a.nonnegative false i,a.nonnegative true i,a.weight_sum i]

theorem Params.trunc (h : weight M e t i ≠ 0) :
    (i:ℝ) ≤ (1 - (if t then 8*e else e^2))*M := by
  apply (div_le_iff₀ a.mpos).mp
  cases t
  · change Shear.stationary e (i/M) ≠ 0 at h
    by_contra! hh
    exact h (if_neg (not_le.mpr hh))
  change Shear.moving e M i ≠ 0 at h
  by_contra! hh
  exact h (if_neg (not_le.mpr hh))

theorem Params.active (h : weight M e t i ≠ 0) : i < M := by
  have he := a.pos
  have hm := a.mpos
  have hu := a.trunc h
  have hx : 0 < (if t then 8*e else e^2)*(M:ℝ) := by split <;> positivity
  exact_mod_cast (show (i:ℝ) < M by linarith only [hx,hu])

theorem Params.gap (h : weight M e t i ≠ 0) :
    2*shift e t*i + 2*(e^3+4*e^6)*((K:ℝ)+i) < (M:ℝ)-i := by
  have hm := a.mpos
  have he := a.pos
  have h1 : (K:ℝ)+i ≤ 2*M := by linarith only [a.le,Nat.cast_lt (α:=ℝ) |>.mpr (a.active h)]
  have h2 : 4*(e^3+4*e^6) < e^2 := by
    have hs : e^6 ≤ e^3 := pow_le_pow_of_le_one he.le a.one (by decide)
    linarith only [mul_le_mul_of_nonneg_right a.small (sq_nonneg e),hs,sq_pos_of_pos he]
  have hu : 2*(e^3+4*e^6)*((K:ℝ)+i) < e^2*M := by
    linarith only [mul_lt_mul_of_pos_right h2 hm,
      mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ e^3+4*e^6)]
  have hx := a.trunc h
  cases t
  · simp only [shift,Bool.false_eq_true,if_false] at hx ⊢
    linarith only [hu,hx]
  simp only [shift,if_true] at hx ⊢
  have hi := Nat.cast_lt (α:=ℝ) |>.mpr (a.active h)
  linarith only [hu,hx,mul_le_mul_of_nonneg_left hi.le he.le,
    mul_le_mul_of_nonneg_right (pow_le_of_le_one he.le a.one (by decide : 2 ≠ 0)) hm.le,
    mul_pos he hm]

end RandomTree.Joint
