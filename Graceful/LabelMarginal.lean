import Graceful.LabelGeometry

noncomputable section
namespace RandomTree.Joint
open Finset Function Screen Placement Slot
open scoped Classical
variable {K M i w j : ℕ} {e : ℝ} {t o : Bool}

open Face
variable {r : Face} {u : Fin (K+M+1)}

theorem Valid.twin_label (v : Valid K M i w j) (r : Face) (u : Fin (K+M+1)) :
    twins K M i w j (label r u) ≤ if j = Joint.recover K i w r u then 1/2 else 0 := by
  unfold twins label
  by_cases h : j = Joint.recover K i w r u
  · rw [if_pos h]
    have hu := v.unique r
    by_cases hh : pick r (path K M i w j false) = u
    · have hh' : pick r (path K M i w j true) ≠ u := by rw [← hh]; exact Ne.symm hu
      simp [hit,hh,hh']
    rw [hit,if_neg hh,zero_add]
    exact div_le_div_of_nonneg_right (hit_le _ _) (by norm_num)
  have hn (o : Bool) : pick r (path K M i w j o) ≠ u := by
    intro he
    exact h (by rw [← he, v.recover r o])
  simp [hit,h,hn]

theorem label_miss (hn : ¬ reaches K M e t r u i) :
    weight M e t i * avg (block K e t i) (fun w => slice K M e t i w (label r u)) = 0 := by
  by_cases hi : weight M e t i = 0
  · rw [hi,zero_mul]
  unfold avg
  rw [sum_eq_zero,zero_div,mul_zero]
  intro w hw
  simp only [slice]
  split
  · rfl
  unfold avg
  rw [sum_eq_zero,zero_div]
  intro j hj
  have h (o : Bool) : pick r (path K M i w j o) ≠ u := fun he =>
    hn ⟨w,j,o,⟨hi,hw,hj⟩,he⟩
  simp [twins,label,hit,h]

variable (a : Params K M e)
include a

theorem Params.label_price (t : Bool) (i : ℕ) :
    0 < 4*e^3*((K:ℝ)+i)-2 ∧
    (1/2:ℝ)/(window K e t i).card ≤ 1/(4*e^3*((K:ℝ)+i)-2) := by
  have hh := (a.larger i).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one a.pos.le a.one (by decide : 3 ≤ 6)) (by positivity))
  have hp : 0 < 4*e^3*((K:ℝ)+i)-2 := by linarith only [hh]
  have hc := Nat.cast_pos (α:=ℝ) |>.mpr (a.win t i).1
  exact ⟨hp,(div_le_div_iff₀ hc hp).mpr (by linarith only [(a.win t i).2.1])⟩

theorem Params.label_term (hi : weight M e t i ≠ 0) (r : Face) (u : Fin (K+M+1)) :
    avg (block K e t i) (fun w => slice K M e t i w (label r u)) ≤
      1/(4*e^3*((K:ℝ)+i)-2) := by
  refine le_trans (avg_le (a.block_estimate t i).1 ?_) (a.label_price t i).2
  intro w hw
  rw [slice]
  split
  · positivity
  apply avg_single (Joint.recover K i w r u) (by norm_num)
  intro j hj
  exact (a.valid ⟨hi,hw,hj⟩).twin_label r u

theorem Params.label_row (t : Bool) (r : Face) (u : Fin (K+M+1)) :
    Shear.Row (e^3) (Joint.slope e t r) (ceilingAt e r (point K M u) t)
      (part K M e t (label r u)) := by
  let S := (range M).filter (reaches K M e t r u)
  refine ⟨S.image (fun i => K+i),2*(dep u:ℝ)-K+Joint.slope e t r*K,
    fun k => 1/(4*e^3*k-2),fun k => weight M e t (k-K),?_,?_⟩
  · rw [sum_image (show Set.InjOn (fun i : ℕ => K+i) (↑S) from fun _ _ _ _ h => Nat.add_left_cancel h)]
    simp only [Nat.add_sub_cancel_left,Nat.cast_add]
    unfold part
    rw [← sum_subset (filter_subset (reaches K M e t r u) (range M)) (by
      intro i hi hn
      exact label_miss (fun he => hn (mem_filter.mpr ⟨hi,he⟩)))]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨w,j,o,s,_⟩ := (mem_filter.mp hi).2
    exact mul_le_mul_of_nonneg_left (a.label_term s.active r u) (a.nonnegative t i)
  intro k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  have h := (mem_filter.mp hi).2
  simp only [Nat.add_sub_cancel_left,Nat.cast_add]
  have hh := (a.label_price t i).1
  refine ⟨by rw [← pow_mul]; exact a.larger i,?_,by positivity,le_rfl,a.clipped h⟩
  rw [show 2*(dep u:ℝ)-K+Joint.slope e t r*K-Joint.slope e t r*((K:ℝ)+i) =
      2*(dep u:ℝ)-K-Joint.slope e t r*i by ring]
  exact a.hits h

theorem Params.label_role (r : Face) (u : Fin (K+M+1)) :
    Shear.RoleLoad e (tilt e r) (point K M u) (total K M e (label r u)) :=
  ⟨_,_,le_rfl,a.label_row false r u,a.label_row true r u⟩

theorem Params.labels (u : Fin (K+M+1)) : ∃ z ∈ Set.Icc (0:ℝ) 1,
    Shear.RoleLoad e 0 z (raw (joint K M e) (parent u)) ∧
    ∃ x y, raw (joint K M e) (Slot.pos u) ≤ x+y ∧
      Shear.RoleLoad e (-2*e) z x ∧ Shear.RoleLoad e (2*e) z y := by
  rw [a.parent_eq,a.pos_eq]
  exact ⟨_,a.unit u,a.label_role A u,_,_,le_rfl,a.label_role X u,a.label_role Y u⟩

end RandomTree.Joint

