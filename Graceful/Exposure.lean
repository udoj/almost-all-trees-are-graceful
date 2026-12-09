import Graceful.LocalPairs

/-! Bounds for adaptive edits. Only the changed coordinates on which
a test can actually depend are counted. -/
noncomputable section
namespace RandomTree.Placement
open Finset Function Colour
open scoped Classical
variable {N : ℕ} {r : Role} {i : Draw N} {D : Finset (Draw N)} {u v : Triple N → ℝ}

def impact (w : Triple N → ℝ) (r : Role) (i : Draw N) (D : Finset (Draw N)) :=
  ∑ j ∈ D, exposure (trials w (r,i)) j

theorem impact_add (u v : Triple N → ℝ) (r : Role) (i : Draw N) (D : Finset (Draw N)) :
    impact (u+v) r i D ≤ impact u r i D + impact v r i D := by
  unfold impact exposure
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z _
  simp only [trials,Pi.add_apply]
  split
  · split
    · exact abs_add_le _ _
    simp
  simp

theorem impact_bound (A : Finset (Fin N)) (S : Finset (Draw N)) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ z, Injective (index z) → index z r = i → u z ≠ 0 →
      withinEnds A z ∧ |u z| ≤ B ∧ ∀ j ∈ D, j ∈ others z r → j ∈ S) :
    impact u r i D ≤ S.card * (16*(A.card:ℝ)*B) := by
  let J := fun j => univ.filter (fun z : Triple N =>
    index z r = i ∧ j ∈ others z r ∧ withinEnds A z)
  have key (j) (hj : j ∈ D) : exposure (trials u (r,i)) j ≤
      if j ∈ S then 16*(A.card:ℝ)*B else 0 := by
    have h1 : exposure (trials u (r,i)) j ≤
        ∑ z, if z ∈ J j ∧ j ∈ S then B else 0 := by
      apply sum_le_sum
      intro z _
      simp only [trials]
      split
      next hm =>
        split
        next he =>
          by_cases hz : u z = 0
          · rw [hz,abs_zero];split <;> first | exact hb | exact le_rfl
          obtain ⟨ha,hu,hs⟩ := h z he.1 he.2 hz
          have ht : z ∈ J j := mem_filter.mpr ⟨mem_univ _,he.2,hm,ha⟩
          rw [if_pos ⟨ht,hs j hj hm⟩]
          exact hu
        rw [abs_zero]
        split <;> first | exact hb | exact le_rfl
      split <;> first | exact hb | exact le_rfl
    refine h1.trans ?_
    by_cases hj' : j ∈ S
    · simp only [hj',and_true,if_true,← sum_filter,filter_mem_eq_inter,univ_inter,
        sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast shared_local r i j A) hb
    simp [hj']
  refine (sum_le_sum key).trans ?_
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right))
    (by positivity)

def depth (i : Draw N) : ℕ :=
  if i.1 then N-1-i.2.val else min i.2.val (N-1-i.2.val)

def live (K : ℕ) (i : Draw N) :=
  i.1 = false ∨ (0 < i.2.val ∧ K ≤ depth i)

def editsAt (K t : ℕ) (D : Finset (Draw N)) :=
  D.filter fun j => live K j ∧ depth j ≤ t

structure SparseEdits (K : ℕ) (ρ : ℝ) (D : Finset (Draw N)) : Prop where
  full : ((D.filter (live K)).card:ℝ) ≤ 3*ρ*((N:ℝ)-1)
  ends : ∀ t, K ≤ t → ((editsAt K t D).card:ℝ) ≤ 5*ρ*t

theorem impact_zero (h : ∀ z, Injective (index z) → index z r = i → u z = 0) :
    impact u r i D ≤ 0 := by
  have ht := impact_bound (D:=D) (u:=u) (r:=r) (i:=i) ∅ ∅ (B:=0) le_rfl
    (fun z hz hi hu => (hu (h z hz hi)).elim)
  simpa using ht

end RandomTree.Placement
