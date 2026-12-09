import Graceful.SampleEdges

noncomputable section
namespace RandomTree.Joint
open Finset Function Screen Placement Slot
open scoped Classical
variable {K M i w j : ℕ} {e : ℝ} {t o : Bool}

variable (a : Params K M e)
include a

theorem Params.length_bound (d u : ℕ) (hd : u+d = M) (hu : u < M) :
    |raw (joint K M e) (diff d) -
      Shear.deposited (start (width K e) u) (width K e (start (width K e) u)) u M e| ≤ 2*e^6 := by
  have h (t : Bool) :
      0 ≤ 2*weight M e t u*prob (block K e t u) u ∧
      2*weight M e t u*prob (block K e t u) u ≤ 2*weight M e t u*e^6 := by
    have hn := a.nonnegative t u
    exact ⟨mul_nonneg (by positivity) (prob_nn _ _),
      mul_le_mul_of_nonneg_left (a.prob_bound t u u) (by positivity)⟩
  have he : Shear.deposited (start (width K e) u) (width K e (start (width K e) u)) u M e =
      deposit K M e false u + deposit K M e true u +
      (weight M e false u + weight M e true u) := by
    simp only [Shear.deposited,deposit,weight,shift,Bool.false_eq_true,if_false,if_true,sub_zero]
  rw [a.diff_eq,total,a.part_edges false hd hu,a.part_edges true hd hu,he,abs_le]
  have hs := mul_le_mul_of_nonneg_right (a.weight_sum u) (pow_nonneg a.pos.le 6)
  constructor <;> linarith only [h false,h true,hs,pow_nonneg a.pos.le 6]

theorem Params.lengths (d : ℕ) (hd : 1 ≤ d) (hD : d ≤ K+M+1-1-K) :
    ∃ (b l w : ℕ) (L : ℝ), L+(K:ℝ)+1 = ((K+M+1:ℕ):ℝ) ∧ (w:ℝ)+d = L ∧
      Shear.Cell b l w L (e^6) ∧
      |raw (joint K M e) (diff d)-Shear.deposited b l w L e| ≤ 10*e^6 := by
  let u := M-d
  have hu : u < M := by unfold u; omega
  have he : u+d = M := by unfold u; omega
  refine ⟨_,_,u,M,by push_cast; ring,by exact_mod_cast he,a.cell hu.le,?_⟩
  exact (a.length_bound d u he hu).trans (by linarith only [pow_nonneg a.pos.le 6])

end RandomTree.Joint

