import Graceful.RawHits

noncomputable section
namespace RandomTree.Joint
open Finset Function Screen Placement Slot
open scoped Classical
variable {K M i w j : ℕ} {e : ℝ} {t o : Bool}

def prob (S : Finset ℕ) (u : ℕ) := avg S (fun x => hit x u)

theorem prob_eq (S : Finset ℕ) (u : ℕ) :
    prob S u = (if u ∈ S then 1 else 0)/(S.card:ℝ) := by
  simp only [prob,avg,hit,sum_ite_eq']

theorem prob_nn (S : Finset ℕ) (u : ℕ) : 0 ≤ prob S u := by
  rw [prob_eq]; split <;> positivity

theorem avg_congr {S : Finset ℕ} {f g : ℕ → ℝ} (h : ∀ j ∈ S, f j = g j) :
    avg S f = avg S g := congrArg (fun y => y / (S.card:ℝ)) (sum_congr rfl h)

theorem avg_sub (S : Finset ℕ) (f g : ℕ → ℝ) :
    avg S (fun j => f j - g j) = avg S f - avg S g := by
  rw [avg,sum_sub_distrib,sub_div,avg,avg]

theorem avg_add (S : Finset ℕ) (f g : ℕ → ℝ) :
    avg S (fun j => f j + g j) = avg S f + avg S g := by
  rw [avg,sum_add_distrib,add_div,avg,avg]

theorem avg_mul (S : Finset ℕ) (f : ℕ → ℝ) (x : ℝ) :
    avg S (fun j => x*f j) = x*avg S f := by
  rw [avg,← mul_sum,mul_div_assoc,avg]

variable (a : Params K M e)
include a

theorem Params.prob_bound (t : Bool) (i u : ℕ) : prob (block K e t i) u ≤ e^6 := by
  rw [prob_eq]
  split
  · exact (a.block_estimate t i).2.1
  rw [zero_div]
  positivity

theorem Params.mass_part (t : Bool) :
    (∑ i ∈ range M, weight M e t i) - M*e^6 ≤ part K M e t (fun _ => 1) := by
  have hsum : M*e^6 = ∑ _i ∈ range M, e^6 := by simp
  rw [hsum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have h : avg (block K e t i) (fun w => slice K M e t i w (fun _ => 1)) =
      1 - prob (block K e t i) i := by
    have hh (w : ℕ) : slice K M e t i w (fun _ => 1) = 1 - hit w i := by
      unfold slice hit
      split
      · norm_num
      simp only [twins,avg_const (a.win t i).1]
      norm_num
    simp only [hh,avg_sub,avg_const (a.block_estimate t i).1,prob]
  rw [h,mul_sub,mul_one]
  exact sub_le_sub_left ((mul_le_of_le_one_left (prob_nn _ _) (a.wle t i)).trans
    (a.prob_bound t i i)) _

end RandomTree.Joint

