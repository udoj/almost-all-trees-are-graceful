import Graceful.Diagonal

noncomputable section
namespace RandomTree.Joint
open Finset Function Screen Placement Slot
open scoped Classical
variable {K M i w j : ℕ} {e : ℝ} {t o : Bool}

def loss (M : ℕ) (c r : ℝ) (i : ℕ) := if (1-c)*M ≤ (i:ℝ) then r else 0

theorem loss_bound (M : ℕ) {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    ∑ i ∈ range M, loss M c r i ≤ (c*M+1)*r := by
  let b := ⌈(1-c)*M⌉₊
  have hb : b ≤ M := Nat.ceil_le.mpr (by linarith only [mul_nonneg hc (Nat.cast_nonneg (α:=ℝ) M)])
  have h : (range M).filter (fun i : ℕ => (1-c)*M ≤ (i:ℝ)) = Ico b M := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico,b,Nat.ceil_le,and_comm]
  unfold loss
  rw [← sum_filter,h,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hb]
  exact mul_le_mul_of_nonneg_right (by unfold b; linarith only [Nat.le_ceil ((1-c)*M)]) hr

variable (a : Params K M e)
include a

theorem Params.cap_loss (hi : i ∈ range M) :
    (i:ℝ)/M ≤ weight M e false i + loss M (4*e) (4*e) i + loss M (e^2) 1 i := by
  have he := a.pos
  have h : (i:ℝ)/M ≤ 1 := by
    exact (div_le_iff₀ a.mpos).mpr (by rw [one_mul]; exact_mod_cast (mem_range.mp hi).le)
  have h1 : 0 ≤ loss M (4*e) (4*e) i := by unfold loss; split <;> positivity
  have h2 : 0 ≤ loss M (e^2) 1 i := by unfold loss; split <;> norm_num
  change (i:ℝ)/M ≤ Shear.stationary e (i/M) + _ + _
  unfold Shear.stationary
  split
  · refine le_add_of_le_of_nonneg ?_ h2
    unfold loss
    split
    · rw [← min_add_add_right]
      exact le_min (by linarith) (by linarith)
    next hu =>
      have ht := (div_lt_iff₀ a.mpos).mpr (lt_of_not_ge hu)
      rw [min_eq_left ht.le,add_zero]
  next hu =>
    have ht := ((le_div_iff₀ a.mpos).mp (le_of_not_ge hu))
    have hh : loss M (e^2) 1 i = 1 := if_pos ht
    rw [hh]
    linarith only [h1,h]

theorem Params.tail_loss (i : ℕ) :
    1 - (i:ℝ)/M ≤ weight M e true i + loss M (8*e) (8*e) i := by
  change 1 - (i:ℝ)/M ≤ Shear.moving e M i + _
  unfold Shear.moving loss
  split
  · exact le_add_of_nonneg_right (by split <;> have := a.pos <;> positivity)
  next hu =>
    have ht := (le_div_iff₀ a.mpos).mp (le_of_not_ge hu)
    rw [if_pos ht]
    linarith

theorem Params.input_mass :
    M - 83*e^2*M ≤ (∑ i ∈ range M, weight M e false i) + ∑ i ∈ range M, weight M e true i := by
  have he := a.pos
  have hi : ∀ i ∈ range M, (1:ℝ) ≤
      weight M e false i + weight M e true i +
      loss M (4*e) (4*e) i + loss M (e^2) 1 i + loss M (8*e) (8*e) i := by
    intro i hm
    linarith only [a.cap_loss hm,a.tail_loss i]
  have hh := sum_le_sum hi
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at hh
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast a.kp
  linarith only [hh,loss_bound M (c:=4*e) (r:=4*e) (by positivity) (by positivity),
    loss_bound M (c:=e^2) (r:=1) (by positivity) (by norm_num),
    loss_bound M (c:=8*e) (r:=8*e) (by positivity) (by positivity),hk,a.cut,a.small]

theorem Params.mass :
    (((K+M+1:ℕ):ℝ)-1)*(1-90*e^2) ≤ ∑ z, joint K M e z := by
  have h := evaluate K M e (fun _ => 1)
  simp only [mul_one,total] at h
  rw [h]
  push_cast
  have h6 := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one a.pos.le a.one (by decide : 2 ≤ 6)) a.mpos.le
  linarith only [a.input_mass,a.mass_part false,a.mass_part true,h6,a.cut,
    mul_nonneg (sq_nonneg e) a.kpos.le,mul_nonneg (sq_nonneg e) a.mpos.le]

end RandomTree.Joint

