import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Finite product laws and an exponential estimate by symmetrization. -/
noncomputable section
namespace RandomTree.Colour
open Finset Function Real
variable {I A B : Type} [Fintype A] [Fintype B]

structure Law (A : Type) [Fintype A] where
  mass : A → ℝ
  pos : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

def mean (p : Law A) (f : A → ℝ) := ∑ a, p.mass a * f a

variable (p : Law A) (q : Law B) (f g : A → ℝ)

theorem constant (c : ℝ) : mean p (fun _ => c) = c := by
  rw [mean,← sum_mul,p.total,one_mul]

theorem mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : mean p f ≤ mean p g :=
  sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h a) (p.pos _))

theorem add : mean p (fun a => f a + g a) = mean p f + mean p g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem sub : mean p (fun a => f a - g a) = mean p f - mean p g := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem mul (c : ℝ) : mean p (fun a => c * f a) = c * mean p f := by
  simp only [mean,mul_sum,mul_left_comm c]

theorem exchange (h : A → B → ℝ) :
    mean p (fun a => mean q (h a)) = mean q (fun b => mean p (fun a => h a b)) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

theorem expectation_exp : exp (mean p f) ≤ mean p (fun a => exp (f a)) := by
  have hh (a : A) : exp (mean p f) * ((f a - mean p f) + 1) ≤ exp (f a) := by
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans_eq ?_
    rw [← exp_add,add_sub_cancel]
  have h := mono p hh
  rw [mul,add,sub,constant,constant,sub_self,zero_add,mul_one] at h
  exact h

theorem symmetrize {c : ℝ} (h : ∀ a b, |f a-f b| ≤ c) :
    mean p (fun a => exp (f a - mean p f)) ≤ exp (c^2/2) := by
  let D := fun a b => exp (f a - f b)
  have h1 (a : A) : exp (f a - mean p f) ≤ mean p (D a) := by
    have hu := expectation_exp p (fun b => f a - f b)
    rw [sub,constant] at hu
    exact hu
  refine (mono p h1).trans ?_
  have hu (a b : A) : D a b + D b a ≤ 2 * exp (c^2/2) := by
    have hl := cosh_le_exp_half_sq (f a-f b)
    rw [Real.cosh_eq,neg_sub] at hl
    have hb : (f a-f b)^2 ≤ c^2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (h a b) 2
    have hx := exp_le_exp.mpr (div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 2))
    unfold D
    linarith
  have hl (a : A) := mono p (hu a)
  simp only [add,constant] at hl
  have hv := mono p hl
  rw [add,constant,← exchange p p D] at hv
  linarith

variable [Fintype I] [DecidableEq I]
def product (P : I → Law A) : Law (I → A) where
  mass x := ∏ i, (P i).mass (x i)
  pos x := prod_nonneg fun i _ => (P i).pos _
  total := by
    rw [← Fintype.prod_sum (fun i a => (P i).mass a)]
    simp only [Law.total,prod_const_one]

def swapAt (i : I) : ((I → A) × A) ≃ ((I → A) × A) where
  toFun z := (update z.1 i z.2, z.1 i)
  invFun z := (update z.1 i z.2, z.1 i)
  left_inv z := by simp
  right_inv z := by simp

theorem resample (P : I → Law A) (i : I) (F : (I → A) → ℝ) :
    mean (product P) (fun x => mean (P i) (fun a => F (update x i a))) =
    mean (product P) F := by
  let g := fun z : (I → A) × A => (product P).mass z.1 * ((P i).mass z.2 * F z.1)
  have h := (swapAt (A:=A) i).sum_comp g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  have hg (x : I → A) (a : A) :
      g (swapAt i (x,a)) = (product P).mass x * ((P i).mass a * F (update x i a)) := by
    dsimp only [g,product,swapAt,Equiv.coe_fn_mk]
    rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul univ
      (fun j => (P j).mass (x j)) (mem_univ i),update_self]
    have he : (∏ j ∈ univ.erase i, (P j).mass (update x i a j)) =
        ∏ j ∈ univ.erase i, (P j).mass (x j) :=
      prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
    rw [he]
    ring
  simp only [hg] at h
  unfold mean
  simp only [mul_sum]
  rw [h]
  apply sum_congr rfl
  intro x _
  dsimp only [g]
  rw [← mul_sum,← sum_mul,(P i).total,one_mul]

end RandomTree.Colour
