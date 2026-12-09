import Graceful.Objectives
import Mathlib.Data.Fintype.Powerset

/-! A deterministic rounding theorem for a saturated fractional matching.
The error constant is independent of the number of vertices and edges. -/
noncomputable section
namespace RandomTree.Rounding
open Finset Real
open scoped Classical
variable {V E J : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype J]
  {s : E → Finset V} {w : E → ℝ} {C : J → E → ℝ}
  {N k L T B t : ℝ} {M : Finset E}

def potential (s : E → Finset V) (w : E → ℝ) (N T : ℝ) (C : J → E → ℝ) : Value E :=
  fun M t => N * (Fintype.card J:ℝ) * vertexEnergy s w M t + goalEnergy s w T C M t

def allowance (r k L B : ℝ) :=
  1 + r*(vertexErr k L (L*B) + goalErr k L)

def factor (r k B T : ℝ) :=
  exp ((exp (k*T)+1)*T) * allowance r k (exp (k*T)) B

theorem allowance_pos {r : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k) (hl : 0 ≤ L) (hb : 0 ≤ B) :
    0 < allowance r k L B := by
  unfold allowance vertexErr goalErr
  positivity

theorem potential_nn (s : E → Finset V) (w : E → ℝ) (hn : 0 ≤ N)
    (T : ℝ) (C : J → E → ℝ) (M : Finset E) (t : ℝ) :
    0 ≤ potential s w N T C M t := by
  unfold potential vertexEnergy goalEnergy
  exact add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _)

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem start_weight (s : E → Finset V) (w : E → ℝ) (e : E) : weight s w ∅ 0 e = w e := by
  simp [weight,Active]

theorem potential_start (hh : ∀ v, load s w v = 1) (N T : ℝ) (C : J → E → ℝ) :
    potential s w N T C ∅ 0 = 0 := by
  have hv (v : V) : dev s w v ∅ 0 = 0 := by
    simp only [dev,discrepancy,sum_empty,zero_add,start_weight,one_mul]
    exact sub_eq_zero.mpr (hh v)
  have ho (j : J) : goal s w T (C j) ∅ 0 = 0 := by
    simp only [goal,discrepancy,sum_empty,zero_add,start_weight,mul_sum,mul_assoc,sub_self]
  simp [potential,vertexEnergy,goalEnergy,hv,ho]

theorem potential_end (hn : 0 ≤ N) (s : E → Finset V) (w : E → ℝ)
    (C : J → E → ℝ) (T : ℝ) (M : Finset E) (j : J) :
    ((∑ e ∈ M, C j e) - target T 0 * (∑ e, w e*C j e))^2 ≤ potential s w N T C M T := by
  have hu : goal s w T (C j) M T = (∑ e ∈ M, C j e) - target T 0 * (∑ e, w e*C j e) := by
    simp [goal,discrepancy,show target T T = 0 by simp [target]]
  rw [← hu]
  have he : 0 ≤ vertexEnergy s w M T := sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity) he) :
    goalEnergy s w T C M T ≤ potential s w N T C M T)
  exact single_le_sum (f:=fun i => (goal s w T (C i) M T)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)

variable [DecidableEq E]

theorem potential_drift (h : Bounds s (weight s w M t) N k L (L*B/N))
    (hn : (Fintype.card V:ℝ) ≤ N) (ht : t ≤ T) (hc : ∀ j e, C j e ∈ Set.Icc (0:ℝ) 1) :
    Drift (weight s w M t) M t (potential s w N T C)
      (L*potential s w N T C M t + N*allowance (Fintype.card J) k L B) := by
  have hn' : 0 ≤ N := zero_le_one.trans h.scale
  have hv := (vertex_drift h hn).scale
    (mul_nonneg hn' (Nat.cast_nonneg (α:=ℝ) (Fintype.card J)))
  have ho := objectives_drift h ht hc
  refine (hv.add ho).mono ?_
  unfold potential allowance
  linarith only [hn']

theorem saturated (h : Bounds s w N k 1 (B/N)) (hn : (Fintype.card V:ℝ) ≤ N)
    (hh : ∀ v, load s w v = 1) (hb : 0 ≤ B) (hT : 0 ≤ T)
    (hc : ∀ j e, C j e ∈ Set.Icc (0:ℝ) 1) :
    ∃ M : Finset E, Matching s M ∧ ∀ j,
      ((∑ e ∈ M, C j e) - target T 0 * (∑ e, w e*C j e))^2 ≤
        N * factor (Fintype.card J) k B T := by
  let S := univ.filter (Matching s)
  have hs (R : Finset E) : R ∈ S ↔ Matching s R := by simp [S]
  have hempty : ∅ ∈ S := (hs _).mpr (by simp [Matching])
  have hpos := lt_of_lt_of_le zero_lt_one h.scale
  have hstep (R : Finset E) (hr : R ∈ S) (u : ℝ) (_ : u ∈ Set.Icc (0:ℝ) T) (e : E) :
      weight s w R u e = 0 ∨ 0 < weight s w R u e ∧ insert e R ∈ S := by
    by_cases he : weight s w R u e = 0
    · exact Or.inl he
    exact Or.inr ⟨lt_of_le_of_ne (weight_nonneg s h.nn R u e) (Ne.symm he),
      (hs _).mpr (active_insert ((hs _).mp hr) (active_of_ne he))⟩
  have hcost := mul_pos hpos
    (allowance_pos (Nat.cast_nonneg (α:=ℝ) (Fintype.card J)) h.rank_nn (exp_pos (k*T)).le hb)
  obtain ⟨R,hr,hu⟩ := minimum_principle S hempty (weight s w) hT (exp_pos (k*T)) hcost
    (F:=potential s w N T C) (potential_start hh N T C)
    (fun U _ u _ => potential_nn s w hpos.le T C U u) hstep
    (fun U _ u ht => potential_drift (h.at_time hb ht U) hn ht.2 hc)
  refine ⟨R,(hs _).mp hr,fun j => (potential_end hpos.le s w C T R j).trans ?_⟩
  exact hu.trans_eq (by unfold factor;ring)

end RandomTree.Rounding
