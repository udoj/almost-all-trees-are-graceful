import Graceful.PathPacking
import Graceful.Leaves
import Graceful.Reserve
import Graceful.Spreading

noncomputable section
namespace RandomTree
open Finset Rounding Fractional
open scoped Classical

namespace Fractional
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]

theorem round_perfect (s : E → Finset I) (hfive : ∀ e, (s e).card = 5)
    {N : ℕ} (hn : 0 < N) (hcard : Fintype.card I ≤ N)
    (hp : ∀ i j, i ≠ j → (univ.filter (fun e => i ∈ s e ∧ j ∈ s e)).card ≤ 80*N)
    {C ε : ℝ} (hc : 0 < C) (he : 0 < ε)
    (hlarge : threshold 1 5 (80*C) 1 ε ≤ N)
    (hw : ∃ u ∈ box E (C/N^2), loads (matrix s) u = 1) :
    ∃ M : Finset E, Matching s M ∧ (Fintype.card I:ℝ) - 5*ε*N ≤ 5*(M.card:ℝ) := by
  obtain ⟨w,hw,hl⟩ := hw
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hh : Packing s w N 5 (80*C) := by
    refine ⟨by exact_mod_cast hn,by exact_mod_cast hcard,by norm_num,by positivity,
      fun e => card_pos.mp (by rw [hfive];decide),fun e => by rw [hfive];norm_num,hw.1,?_,?_⟩
    · intro i
      have h := congrFun hl i
      rw [load_eq] at h
      exact h.le
    intro i j hij
    rw [link_shared,matrix_shared]
    refine (sum_le_sum (fun e _ => hw.2 e)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hp i j hij)) (by positivity :
      0 ≤ C/(N:ℝ)^2)).trans
    push_cast
    apply le_of_eq
    field_simp;ring
  have hmass : (Fintype.card I:ℝ) = (∑ e, w e)*5 := by
    have hm (e : E) : ∑ i, matrix s e i = (5:ℝ) := by
      simp [matrix,inc,sum_boole,hfive]
    calc
      _ = ∑ i, loads (matrix s) w i := by simp [hl]
      _ = _ := by simp only [load_eq];rw [sum_comm,sum_mul];simp only [← mul_sum,hm]
  have hbound : threshold (Fintype.card Unit) 5 (80*C) 1 ε ≤ (N:ℝ) := by simpa using hlarge
  obtain ⟨M,hM,hmatch⟩ := Rounding.round (C:=fun (_ : Unit) (_ : E) => (1:ℝ)) hh
    zero_lt_one he (fun _ _ => ⟨zero_le_one,le_rfl⟩) hbound
  have hu := (abs_le.mp (hmatch ())).1
  simp only [mul_one,sum_const,nsmul_eq_mul] at hu
  exact ⟨M,hM,by linarith only [hu,hmass]⟩

end Fractional

namespace Placement
variable {N r : ℕ} {U : Finset (Slot N)} {C ε : ℝ}

abbrev incidence (U : Finset (Slot N)) := matrix (block U)

structure RepairData (U : Finset (Slot N)) (r : ℕ) (C : ℝ) where
  O : Finset ↥U
  δ : ℝ
  a : ℝ
  hd : 0 ≤ δ
  ha : 0 ≤ a
  S : Spread (incidence U) O δ
  W : Comparisons (incidence U) (side U) O
  v : ↥(paths U) → ℝ
  mass : ∑ e, v e = 1
  smooth : ∀ i, |loads (incidence U) v i| ≤ a
  support : ∀ i ∉ O, loads (incidence U) v i = 0
  M : ℝ
  hM : 0 ≤ M
  cost : (Fintype.card ↥U:ℝ) = 5*r → |(∑ e, S.filled e) - r| ≤ M
  floor : ∀ e, M*|v e| + (δ+M*a)*(W.rate * (2*(Fintype.card ↥U:ℝ)) * W.uses e) ≤ S.u e
  cap : ∀ e, 2*S.filled e ≤ C/N^2

theorem RepairData.perfect (d : RepairData U r C) (hu : ∀ j, profile U j = quota r j) :
    ∃ u ∈ box ↥(paths U) (C/N^2), loads (incidence U) u = 1 := by
  have hs : (Fintype.card ↥U:ℝ) = 5*r := by
    have hh := group_profile U
    simp [hu,quota] at hh
    rw [Fintype.card_coe]
    exact_mod_cast (show U.card = 5*r by omega)
  apply repair_mass (q:=fun j => if j = (0:Fin 3) then (1:ℝ) else 2) d.S d.W
    d.hM d.hd d.ha _ _ d.v d.mass d.smooth d.support (d.cost hs) d.floor d.cap
  · intro e j
    rw [incidence,matrix_sum,block_profile]
    by_cases hj : j = 0 <;> simp [hj]
  intro j
  rw [side_size,hu,quota]
  by_cases hj : j = 0 <;> simp [hj,mul_comm]

end Placement
end RandomTree
