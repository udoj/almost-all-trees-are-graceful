import Graceful.Middle
import Graceful.Tests

noncomputable section
namespace RandomTree.Prune
open Finset Function Placement Colour Real
open scoped Classical
variable {N K : ℕ} {B : Finset (Fin N)} {p : Law Hue}

theorem query_bound (hB : B.card ≤ K) (x : Fin N) :
    (queries B x).card ≤ K+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans hB) _)

theorem reserve_exposure (hB : B.card ≤ K) (i : Draw N) :
    exposure (reserveTest B) i ≤ 1 + 2*(K:ℝ) := by
  let U := insert i.2 (blocked B {i.2.val})
  have hu : U.card ≤ 1 + 2*K := by
    have h := blocked_count B {i.2.val}
    rw [card_singleton,mul_one] at h
    exact (card_insert_le _ _).trans (by omega)
  have hs (x) (hx : i ∈ queries B x) : x ∈ U := by
    rcases mem_insert.mp hx with he|he
    · exact mem_insert.mpr (Or.inl (by rw [he]))
    obtain ⟨y,hy,he⟩ := mem_image.mp he
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨y,hy,mem_biUnion.mpr
      ⟨i.2.val,mem_singleton_self _,mem_filter.mpr ⟨mem_univ _,by rw [← he];rfl⟩⟩⟩)
  refine le_trans (b:=(U.card:ℝ)) ?_ (by exact_mod_cast hu)
  rw [show (U.card:ℝ) = ∑ x : Fin N, if x ∈ U then (1:ℝ) else 0 by simp]
  apply sum_le_sum
  intro x _
  simp only [reserveTest]
  by_cases hh : i ∈ queries B x
  · rw [if_pos hh,if_pos (hs x hh)]
    split <;> norm_num
  rw [if_neg hh]
  split <;> norm_num

def rate (p : Law Hue) (K : ℕ) := (p.mass 1)^(K+1)/16

theorem rate_pos (hp : 0 < p.mass 1) (K : ℕ) : 0 < rate p K := by
  unfold rate
  positivity

theorem reserve_mean (p : Law Hue) (hB : B.card ≤ K) (hn : 16*(K*K+K+1) ≤ N) :
    2*(rate p K * N) ≤ forecast (fun _ => p) (reserveTest B) := by
  have hq : p.mass 1 ≤ 1 := (single_le_sum (f:=p.mass) (fun i _ => p.pos i)
    (mem_univ 1)).trans p.total.le
  have hc : N ≤ 8*(clean B).card := by
    have h := clean_size B
    have := Nat.mul_le_mul hB hB
    omega
  have he : 2*(rate p K*N) ≤ (clean B).card*(p.mass 1)^(K+1) := by
    unfold rate
    have h₁ : (N:ℝ) ≤ 8*(clean B).card := by exact_mod_cast hc
    linarith only [mul_le_mul_of_nonneg_right h₁ (pow_nonneg (p.pos 1) (K+1))]
  apply he.trans
  rw [← nsmul_eq_mul,← sum_const,show clean B = univ.filter (· ∈ clean B) by simp,sum_filter]
  apply sum_le_sum
  intro x _
  simp only [reserveTest,prod_const]
  split
  · rw [one_mul]
    exact pow_le_pow_of_le_one (p.pos 1) hq (query_bound hB x)
  simp

abbrev Lists (N K : ℕ) := Fin K → Option (Fin N)

def decode (a : Lists N K) := univ.biUnion fun i => (a i).toFinset

theorem decode_size (a : Lists N K) : (decode a).card ≤ K := by
  refine card_biUnion_le.trans ?_
  apply le_trans (b:=∑ _ : Fin K, 1) _ (by simp)
  apply sum_le_sum
  intro i _
  cases a i <;> simp

theorem coded (hB : B.card ≤ K) : ∃ a : Lists N K, decode a = B := by
  let a : Lists N K := fun i =>
    if hi : i.val < B.card then some (B.equivFin.symm ⟨i.val,hi⟩).val else none
  refine ⟨a,?_⟩
  ext x
  rw [decode,mem_biUnion]
  constructor
  · rintro ⟨i,_,hi⟩
    unfold a at hi
    split at hi
    next h =>
      simp at hi
      rw [hi]
      exact Subtype.property _
    simp at hi
  intro hx
  let j := B.equivFin ⟨x,hx⟩
  refine ⟨⟨j.val,lt_of_lt_of_le j.isLt hB⟩,mem_univ _,?_⟩
  dsimp only [a]
  rw [dif_pos j.isLt]
  simp [j]

end RandomTree.Prune
