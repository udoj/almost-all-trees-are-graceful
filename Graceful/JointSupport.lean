import Graceful.Sampler

noncomputable section
namespace RandomTree.Joint
open Finset Function Screen Placement Slot
open scoped Classical
variable {K M i w j : ℕ} {e : ℝ} {t o : Bool}

variable {z : Triple (K+M+1)}

theorem zero_slice (h : ∀ j ∈ window K e t i, w ≠ i → ∀ o, path K M i w j o ≠ z) :
    slice K M e t i w (fun y => hit y z) = 0 := by
  unfold slice avg
  split
  · rfl
  next hw =>
    rw [sum_eq_zero,zero_div]
    intro j hj
    simp [twins,hit,h j hj hw false,h j hj hw true]

theorem zero_term (h : ∀ w j, Sample K M e t i w j → w ≠ i → ∀ o, path K M i w j o ≠ z) :
    weight M e t i * avg (block K e t i) (fun w => slice K M e t i w (fun y => hit y z)) = 0 := by
  by_cases hi : weight M e t i = 0
  · rw [hi,zero_mul]
  unfold avg
  rw [sum_eq_zero,zero_div,mul_zero]
  exact fun w hw => zero_slice (fun j hj => h w j ⟨hi,hw,hj⟩)

theorem realized (hz : joint K M e z ≠ 0) :
    ∃ t i w j o, Sample K M e t i w j ∧ w ≠ i ∧ path K M i w j o = z := by
  by_contra! h
  have h0 (t : Bool) : part K M e t (fun y => hit y z) = 0 :=
    sum_eq_zero fun i _ => zero_term fun w j hs hw o => h t i w j o hs hw
  exact hz (by rw [joint,total,h0,h0,add_zero])

variable (a : Params K M e)
include a

theorem Params.support (z : Triple (K+M+1)) (hz : joint K M e z ≠ 0) :
    good3 K z.2.1 z.1 z.2.2 := by
  obtain ⟨t,i,w,j,o,hs,hw,rfl⟩ := realized hz
  exact (a.valid hs).good o hw

theorem Params.window_size (t : Bool) (i : ℕ) :
    e^3*((K:ℝ)+i) ≤ (window K e t i).card := by
  have h := (a.larger i).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one a.pos.le a.one (by decide : 3 ≤ 6)) (by positivity))
  linarith only [h,(a.win t i).2.1]

theorem Params.atom (t : Bool) (hi : i = M-distLabel z.2.1 z.2.2) (hm : i < M) :
    part K M e t (fun y => hit y z) ≤ 5/(e^9*((K:ℝ)+i)^2) := by
  have he := a.pos
  have hk := a.kpos
  have hJ := (a.win t i).1
  have hB := (a.block_estimate t i).1
  unfold part
  rw [sum_eq_single_of_mem i (mem_range.mpr hm)]
  · by_cases h : weight M e t i = 0
    · rw [h,zero_mul]; positivity
    let W := M-distLabel z.2.1 z.1
    let J := dep z.2.1
    have h0 : ∀ w ∈ block K e t i, slice K M e t i w (fun y => hit y z) ≤
        if w = W then 1/((window K e t i).card:ℝ) else 0 := by
      intro w hw
      by_cases hw' : w = W
      · rw [if_pos hw',slice]
        split
        · positivity
        refine avg_single J (by norm_num) ?_
        intro j hj
        by_cases hj' : j = J
        · rw [if_pos hj',twins]
          linarith only [hit_le (path K M i w j false) z,hit_le (path K M i w j true) z]
        have hj0 (o : Bool) : path K M i w j o ≠ z := by
          intro hz
          exact hj' (by unfold J; rw [← hz]; exact ((a.valid ⟨h,hw,hj⟩).decode o).2.2)
        simp [hj',twins,hit,hj0]
      rw [if_neg hw',zero_slice]
      intro j hj _ o hz
      exact hw' (by unfold W; rw [← hz]; exact ((a.valid ⟨h,hw,hj⟩).decode o).2.1)
    refine (mul_le_mul_of_nonneg_left (avg_single W (by positivity) h0) (a.nonnegative t i)).trans ?_
    refine (mul_le_of_le_one_left (by positivity) (a.wle t i)).trans ?_
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hb := (a.block_estimate t i).2.2.1
    have hj := a.window_size t i
    calc
      _ = (e^3*((K:ℝ)+i)) * (e^6*((K:ℝ)+i)) := by ring
      _ ≤ ((window K e t i).card:ℝ) * (5*(block K e t i).card) :=
        mul_le_mul hj hb (by positivity) (by positivity)
      _ = _ := by ring
  intro l _ hl
  apply zero_term
  intro w j hs _ o hz
  apply hl
  rw [hi,← hz]
  exact ((a.valid hs).decode o).1

theorem Params.localPart : Localized K 1 e (joint K M e) := by
  intro z hz
  obtain ⟨t,i,w,j,o,hs,_,rfl⟩ := realized hz
  have v := a.valid hs
  refine ⟨K+i,Nat.le_add_right _ _,?_,v.depths o⟩
  rw [abs_of_nonneg (a.nn _),one_pow,one_mul,Nat.cast_add,joint,total]
  have hh := (v.decode o).1
  have he := a.pos
  have hk := a.kpos
  refine (add_le_add (a.atom false hh v.ii) (a.atom true hh v.ii)).trans ?_
  rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end RandomTree.Joint

