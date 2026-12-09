import Graceful.Interval
import Graceful.Frames

/-! A bound for simultaneous tests on the same colouring. Each test
may have its own sample space and use a different interval of labels. -/
noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology

abbrev Label (m : ℕ) := Fin (m+1)
abbrev Slots (m : ℕ) := Finset (Slot (m+1))
abbrev Index (m : ℕ) := Draw (m+1)
abbrev TestOn (m : ℕ) := Slots m → Prop
def atSlot (m : ℕ) := draw (Nat.succ_pos m)

structure Size (m K : ℕ) (q ξ : ℝ) (p : Law Hue) : Prop where
  positive : 0 < q
  small : q < 1/100
  frac : 0 < ξ
  mass : ∀ i, q ≤ p.mass i
  lower : ξ*m ≤ K
  upper : 10*K ≤ m
  length : 10000 ≤ K
  large : 10^8 ≤ q^5*m
  sparse : tolerance q (accuracy q) ≤ q^4/10^8

def rate (q ξ : ℝ) := (q^4*ξ/10000)^2/256

variable {m : ℕ}
def fails (K : ℕ) (q : ℝ) (P : TestOn m) (x : Index m → Hue) :=
  ∃ U, Allowed K q (accuracy q) (Screen.domain (m+1) K) U x ∧ ¬ P U

def Risk (p : Law Hue) (K : ℕ) (q ξ : ℝ) (n : ℕ) (P : TestOn m) :=
  prob (product fun _ => p) (fails K q P) ≤ (n:ℝ) * (2 * Real.exp (-(rate q ξ*m)))

variable {K n b : ℕ} {q ξ : ℝ} {p : Law Hue} {P Q : TestOn m}

theorem Risk.weaken (h : Risk p K q ξ n P) (f : ∀ U, P U → Q U) : Risk p K q ξ n Q := by
  refine (prob_le _ ?_).trans h
  rintro x ⟨U,hu,hq⟩
  exact ⟨U,hu,fun hp => hq (f U hp)⟩

theorem Risk.trivial (h : ∀ U, P U) : Risk p K q ξ n P := by
  have hf (x : Index m → Hue) : ¬fails K q P x := by
    rintro ⟨U,_,hn⟩
    exact hn (h U)
  unfold Risk prob
  simp only [if_neg (hf _),constant]
  positivity

theorem Risk.both (hp : Risk p K q ξ n P) (hq : Risk p K q ξ b Q) :
    Risk p K q ξ (n+b) (fun U => P U ∧ Q U) := by
  let Z : Bool → (Index m → Hue) → Prop := fun t => if t then fails K q Q else fails K q P
  unfold Risk
  refine (union_bound _ _ Z ?_).trans ?_
  · rintro x ⟨U,hu,hn⟩
    by_cases h : P U
    · exact ⟨true,U,hu,fun ha => hn ⟨h,ha⟩⟩
    exact ⟨false,U,hu,h⟩
  rw [Fintype.sum_bool,Nat.cast_add,add_mul,add_comm]
  exact add_le_add hp hq

theorem Risk.all {I : Type} [Fintype I] {F : I → TestOn m}
    (h : ∀ i, Risk p K q ξ n (F i)) :
    Risk p K q ξ (Fintype.card I*n) (fun U => ∀ i, F i U) := by
  unfold Risk
  refine (union_bound _ _ (fun i => fails K q (F i)) ?_).trans ?_
  · rintro x ⟨U,hu,hn⟩
    obtain ⟨i,hi⟩ := not_forall.mp hn
    exact ⟨i,U,hu,hi⟩
  refine (sum_le_sum (s:=univ) (fun i _ => show _ ≤ _ from h i)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Nat.cast_mul,mul_assoc]

theorem Size.qle (a : Size m K q ξ p) : q ≤ 1 := by linarith only [a.small]
theorem Size.mpos (a : Size m K q ξ p) : 0 < (m:ℝ) := by
  have := a.length
  have := a.upper
  exact_mod_cast (show 0 < m by omega)
theorem Size.N (a : Size m K q ξ p) : 100000 ≤ m := by
  have := a.length
  have := a.upper
  omega

end RandomTree.Supply
