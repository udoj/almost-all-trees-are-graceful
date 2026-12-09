import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! Estimates for a weighted finite hypergraph. The index set may contain
several different edges with the same vertex set. -/
noncomputable section
namespace RandomTree.Rounding
open Finset
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype E] (s : E → Finset V)

def inc (v : V) (e : E) : ℝ := if v ∈ s e then 1 else 0
def hit (S : Finset V) (e : E) : ℝ := if Disjoint S (s e) then 0 else 1
def load (x : E → ℝ) (v : V) := ∑ e, x e * inc s v e
def amount (x : E → ℝ) (S : Finset V) := ∑ e, x e * hit s S e
def link (x : E → ℝ) (u v : V) := load s (fun e => x e * inc s u e) v
def lost (x : E → ℝ) (v : V) (S : Finset V) :=
  amount s (fun e => x e * inc s v e) S

omit [Fintype E] in
theorem inc_nn (v : V) (e : E) : 0 ≤ inc s v e := by unfold inc;split <;> norm_num

omit [Fintype E] in
theorem hit_nn (S : Finset V) (e : E) : 0 ≤ hit s S e := by unfold hit;split <;> norm_num

omit [Fintype E] in
theorem hit_symm (e f : E) : hit s (s e) f = hit s (s f) e := by
  unfold hit
  by_cases h : Disjoint (s e) (s f)
  · simp [h,h.symm]
  have hh : ¬ Disjoint (s f) (s e) := fun he => h he.symm
  simp [h,hh]

variable {s} {x : E → ℝ} {k N L q : ℝ}

theorem load_nn (s : E → Finset V) (hx : ∀ e, 0 ≤ x e) (v : V) : 0 ≤ load s x v :=
  sum_nonneg fun e _ => mul_nonneg (hx e) (inc_nn _ _ _)

theorem amount_nn (s : E → Finset V) (hx : ∀ e, 0 ≤ x e) (S : Finset V) :
    0 ≤ amount s x S := sum_nonneg fun e _ => mul_nonneg (hx e) (hit_nn _ _ _)

theorem lost_nn (s : E → Finset V) (hx : ∀ e, 0 ≤ x e) (v : V) (S : Finset V) :
    0 ≤ lost s x v S := amount_nn _ (fun e => mul_nonneg (hx e) (inc_nn _ _ _)) _

theorem amount_insert (s : E → Finset V) (x : E → ℝ) (v : V) (S : Finset V) :
    amount s x (insert v S) = load s x v + amount s x S - lost s x v S := by
  simp only [amount,load,lost,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hv : v ∈ s e
  · simp [inc,hit,hv,disjoint_insert_left]
  simp [inc,hit,hv,disjoint_insert_left]

theorem union_le (s : E → Finset V) (hx : ∀ e, 0 ≤ x e) (S : Finset V) :
    amount s x S ≤ ∑ v ∈ S, load s x v := by
  induction S using Finset.induction_on with
  | empty => simp [amount,hit]
  | @insert v S hv ih =>
    rw [sum_insert hv,amount_insert]
    exact (sub_le_self _ (lost_nn s hx v S)).trans (by gcongr)

theorem amount_le (hx : ∀ e, 0 ≤ x e) (hl : ∀ v, load s x v ≤ L) (hL : 0 ≤ L)
    {S : Finset V} (hk : (S.card:ℝ) ≤ k) : amount s x S ≤ k*L := by
  refine (union_le s hx S).trans ?_
  have hu := sum_le_card_nsmul S (load s x) L (fun v _ => hl v)
  rw [nsmul_eq_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right hk hL)

theorem lost_le (hx : ∀ e, 0 ≤ x e) (hq : 0 ≤ q)
    (hp : ∀ u v, u ≠ v → link s x u v ≤ q)
    {v : V} {S : Finset V} (hv : v ∉ S) (hk : (S.card:ℝ) ≤ k) :
    lost s x v S ≤ k*q :=
  by
    let y := fun e => x e * inc s v e
    have hu := union_le s (x:=y) (fun e => mul_nonneg (hx e) (inc_nn _ _ _)) S
    have hh := sum_le_card_nsmul S (load s y) q
      (fun u h => hp v u (by rintro rfl; exact hv h))
    rw [nsmul_eq_mul] at hh
    exact hu.trans (hh.trans (mul_le_mul_of_nonneg_right hk hq))

theorem lost_mem (s : E → Finset V) (x : E → ℝ) {v : V} {S : Finset V} (hv : v ∈ S) :
    lost s x v S = load s x v := by
  apply sum_congr rfl
  intro e _
  by_cases hu : v ∈ s e
  · have h : ¬ Disjoint S (s e) := fun he => disjoint_left.mp he hv hu
    simp [hit,h]
  simp [inc,hu]

theorem overlap_le (hx : ∀ e, 0 ≤ x e) (hq : 0 ≤ q)
    (hp : ∀ u v, u ≠ v → link s x u v ≤ q)
    {S : Finset V} (hk : (S.card:ℝ) ≤ k) :
    (∑ v ∈ S, load s x v) - amount s x S ≤ S.card * (k*q) := by
  induction S using Finset.induction_on with
  | empty => simp [amount,hit]
  | @insert v S hv ih =>
    rw [card_insert_of_not_mem hv,Nat.cast_add,Nat.cast_one] at hk ⊢
    have hl : (S.card:ℝ) ≤ k := by linarith
    have hu := lost_le hx hq hp hv hl
    rw [sum_insert hv,amount_insert]
    linarith [ih hl]

variable [Fintype V]

omit [Fintype E] in
theorem sum_inc (s : E → Finset V) (e : E) (g : V → ℝ) :
    ∑ v, g v * inc s v e = ∑ v ∈ s e, g v := by
  simp only [inc,mul_ite,mul_one,mul_zero,sum_ite_mem,univ_inter]

theorem mass_le (hn : (Fintype.card V:ℝ) ≤ N) (hs : ∀ e, (s e).Nonempty)
    (hx : ∀ e, 0 ≤ x e) (hl : ∀ v, load s x v ≤ L) (hL : 0 ≤ L) :
    (∑ e, x e) ≤ N*L := by
  have hu := amount_le hx hl hL (S:=univ) (by simpa using hn : ((univ : Finset V).card:ℝ) ≤ N)
  refine le_trans (le_of_eq ?_) hu
  apply sum_congr rfl
  intro e _
  obtain ⟨v,hv⟩ := hs e
  have hh : ¬ Disjoint univ (s e) := fun h => disjoint_left.mp h (mem_univ v) hv
  simp [hit,hh]

end RandomTree.Rounding
