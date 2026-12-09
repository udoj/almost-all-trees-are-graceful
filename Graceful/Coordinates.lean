import Graceful.Bands

noncomputable section
namespace RandomTree.Joint
open Finset Function Screen Placement Slot
open scoped Classical
variable {K M i w j : ℕ} {e : ℝ} {t o : Bool}

inductive Face where
  | A | X | Y
open Face

def axis (K i w j : ℕ) : Face → ℕ
  | A => K+w-j
  | X => j
  | Y => K+i-j

def tilt (e : ℝ) : Face → ℝ
  | A => 0
  | X => -2*e
  | Y => 2*e

def slope (e : ℝ) (t : Bool) (r : Face) := if t then 1+tilt e r else 1

structure Valid (K M i w j : ℕ) : Prop where
  wi : w < M
  ii : i < M
  jw : j ≤ K+w
  ji : j ≤ K+i
  band : ∀ r, 2*axis K i w j r < K+M ∧ K+i ≤ 3*axis K i w j r ∧
    5*axis K i w j r ≤ 3*(K+i)

structure Sample (K M : ℕ) (e : ℝ) (t : Bool) (i w j : ℕ) : Prop where
  active : weight M e t i ≠ 0
  inB : w ∈ block K e t i
  inW : j ∈ window K e t i

variable (a : Params K M e)
include a

private theorem strip (hi : weight M e t i ≠ 0) (d : ℝ)
    (h : |2*d-((K:ℝ)+i)| ≤ 2*shift e t*i+2*(e^3+4*e^6)*((K:ℝ)+i)) :
    2*d < (K:ℝ)+M ∧ (K:ℝ)+i ≤ 3*d ∧ 5*d ≤ 3*((K:ℝ)+i) := by
  have hk : 0 ≤ (K:ℝ)+i := by positivity
  obtain ⟨h1,h2⟩ := abs_le.mp h
  refine ⟨by linarith only [h2,a.gap hi],?_⟩
  have hs := mul_le_mul_of_nonneg_right (a.shift_range t).2 (Nat.cast_nonneg (α:=ℝ) i)
  constructor <;> linarith only [hs,h1,h2,hk,Nat.cast_nonneg (α:=ℝ) K,
    mul_le_mul_of_nonneg_right a.sigma hk,mul_le_mul_of_nonneg_right a.tau hk]

set_option maxHeartbeats 800000 in
theorem Params.valid (s : Sample K M e t i w j) : Valid K M i w j := by
  obtain ⟨w1,w2⟩ := abs_le.mp ((a.block_estimate t i).2.2.2 w s.inB)
  obtain ⟨j1,j2⟩ := abs_le.mp ((a.win t i).2.2 j s.inW)
  unfold centre at j1 j2
  have hs := mul_nonneg (a.shift_range t).1 (Nat.cast_nonneg (α:=ℝ) i)
  have ht : 0 ≤ e^6*((K:ℝ)+i) := by positivity
  have ha := strip a s.active ((K:ℝ)+w-j) (by
    rw [abs_le]; constructor <;> linarith only [w1,w2,j1,j2,hs])
  have hx := strip a s.active j (by
    rw [abs_le]; constructor <;> linarith only [j1,j2,hs,ht])
  have hy := strip a s.active ((K:ℝ)+i-j) (by
    rw [abs_le]; constructor <;> linarith only [j1,j2,hs,ht])
  have hw : j ≤ K+w := by
    exact_mod_cast (show (j:ℝ) ≤ K+w by linarith only [ha.2.1,Nat.cast_nonneg (α:=ℝ) i,a.kpos])
  have hi : j ≤ K+i := by
    exact_mod_cast (show (j:ℝ) ≤ K+i by linarith only [hy.2.1,Nat.cast_nonneg (α:=ℝ) i,a.kpos])
  have wm : w < M := by exact_mod_cast (show (w:ℝ) < M by linarith only [ha.1,hx.1])
  refine ⟨wm,a.active s.active,hw,hi,?_⟩
  rw [← Nat.cast_add,← Nat.cast_sub hw] at ha
  rw [← Nat.cast_add (R:=ℝ) K i,← Nat.cast_sub hi] at hy
  intro r
  cases r <;> simp only [axis]
  · exact_mod_cast ha
  · exact_mod_cast hx
  · exact_mod_cast hy

theorem Params.axis_bound (s : Sample K M e t i w j) (r : Face) :
    |2*(axis K i w j r:ℝ) - K - slope e t r*i| ≤ 2*(e^3*(1+4*e^3))*((K:ℝ)+i) := by
  obtain ⟨w1,w2⟩ := abs_le.mp ((a.block_estimate t i).2.2.2 w s.inB)
  obtain ⟨j1,j2⟩ := abs_le.mp ((a.win t i).2.2 j s.inW)
  unfold centre at j1 j2
  have v := a.valid s
  have ht : 0 ≤ e^6*((K:ℝ)+i) := by positivity
  cases r <;> cases t <;>
    simp only [axis, Nat.cast_sub v.jw, Nat.cast_sub v.ji,Nat.cast_add,
      slope,tilt,shift,Bool.false_eq_true,if_false,if_true] at w1 w2 j1 j2 ⊢ <;>
    rw [abs_le] <;> constructor <;> linarith only [w1,w2,j1,j2,ht]

end RandomTree.Joint

