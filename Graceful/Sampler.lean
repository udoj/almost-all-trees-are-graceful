import Graceful.Reflected

noncomputable section
namespace RandomTree.Joint
open Finset Function Screen Placement Slot
open scoped Classical
variable {K M i w j : ℕ} {e : ℝ} {t o : Bool}

variable {S : Finset ℕ} {f g : ℕ → ℝ} {x : ℝ}

def avg (S : Finset ℕ) (f : ℕ → ℝ) := (∑ i ∈ S, f i)/(S.card:ℝ)
theorem avg_mono (h : ∀ i ∈ S, f i ≤ g i) : avg S f ≤ avg S g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)
theorem avg_const (h : 0 < S.card) (x : ℝ) : avg S (fun _ => x) = x := by
  have hp : (S.card:ℝ) ≠ 0 := by positivity
  simp [avg,mul_div_cancel_left₀ _ hp]
theorem avg_le (h : 0 < S.card) (hx : ∀ i ∈ S, f i ≤ x) : avg S f ≤ x :=
  (avg_mono (g:=fun _ => x) hx).trans_eq (avg_const h x)
theorem avg_single (u : ℕ) (hx : 0 ≤ x)
    (hh : ∀ i ∈ S, f i ≤ if i = u then x else 0) :
    avg S f ≤ x/S.card := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (sum_le_sum hh).trans ?_
  rw [sum_ite_eq']
  split <;> simp [hx]

theorem avg_eval {α : Type} [Fintype α] (S : Finset ℕ) (p : ℕ → α → ℝ) (f : α → ℝ) :
    ∑ z, avg S (fun j => p j z)*f z = avg S (fun j => ∑ z, p j z * f z) := by
  simp only [avg,div_mul_eq_mul_div,sum_mul,← summed_div]
  rw [sum_comm]

def hit {α : Type} [DecidableEq α] (u v : α) : ℝ := if u = v then 1 else 0
theorem hit_nn {α : Type} [DecidableEq α] (u v : α) : 0 ≤ hit u v := by
  unfold hit; split <;> norm_num
theorem hit_le {α : Type} [DecidableEq α] (u v : α) : hit u v ≤ 1 := by
  unfold hit; split <;> norm_num

def twins (K M i w j : ℕ) (f : Triple (K+M+1) → ℝ) :=
  (f (path K M i w j false) + f (path K M i w j true))/2

def slice (K M : ℕ) (e : ℝ) (t : Bool) (i w : ℕ) (f : Triple (K+M+1) → ℝ) :=
  if w = i then 0 else avg (window K e t i) (fun j => twins K M i w j f)

def part (K M : ℕ) (e : ℝ) (t : Bool) (f : Triple (K+M+1) → ℝ) :=
  ∑ i ∈ range M, weight M e t i * avg (block K e t i) (fun w => slice K M e t i w f)

def total (K M : ℕ) (e : ℝ) (f : Triple (K+M+1) → ℝ) :=
  part K M e false f + part K M e true f

def joint (K M : ℕ) (e : ℝ) (z : Triple (K+M+1)) := total K M e (fun y => hit y z)

theorem part_eval (K M : ℕ) (e : ℝ) (t : Bool) (f : Triple (K+M+1) → ℝ) :
    ∑ z, part K M e t (fun y => hit y z)*f z = part K M e t f := by
  simp only [part,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum,avg_eval]
  congr 1
  unfold avg
  congr 1
  refine sum_congr rfl fun w _ => ?_
  by_cases h : w = i
  · simp [slice,h]
  simp only [slice,if_neg h]
  rw [avg_eval]
  unfold avg
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp [twins,hit,div_mul_eq_mul_div,← summed_div,add_mul,sum_add_distrib,ite_mul]

theorem evaluate (K M : ℕ) (e : ℝ) (f : Triple (K+M+1) → ℝ) :
    ∑ z, joint K M e z*f z = total K M e f := by
  simp only [joint,total,add_mul,sum_add_distrib,part_eval]

variable (a : Params K M e)
include a

theorem Params.nn (z : Triple (K+M+1)) : 0 ≤ joint K M e z := by
  suffices h : ∀ t, 0 ≤ part K M e t (fun y => hit y z) from add_nonneg (h false) (h true)
  intro t
  refine sum_nonneg fun i _ => mul_nonneg (a.nonnegative t i)
    (div_nonneg (sum_nonneg fun w _ => ?_) (by positivity))
  dsimp only [slice]
  split
  · exact le_rfl
  exact div_nonneg (sum_nonneg fun j _ =>
    div_nonneg (add_nonneg (hit_nn _ _) (hit_nn _ _)) (by norm_num)) (by positivity)

end RandomTree.Joint

