import Graceful.LabelLoads
import Graceful.Interval

/-! Exact preimages of the floor map in the difference marginal.
The input can be extended by zero beyond its support. -/
noncomputable section
namespace RandomTree.Shear
open Finset
open scoped Classical
variable {b l i : ℕ} {α τ c : ℝ}

def preimageBlock (b l : ℕ) (α : ℝ) :=
  Ico ⌈(b:ℝ)/α⌉₊ ⌈((b:ℝ)+l)/α⌉₊

theorem mem_preimage (ha : 0 < α) :
    i ∈ preimageBlock b l α ↔ b ≤ ⌊α*i⌋₊ ∧ ⌊α*i⌋₊ < b+l := by
  have hn : 0 ≤ α*i := by positivity
  rw [preimageBlock,mem_Ico,Nat.ceil_le,Nat.lt_ceil,div_le_iff₀ ha,lt_div_iff₀ ha,
    Nat.le_floor_iff hn,Nat.floor_lt hn,Nat.cast_add,mul_comm α]

theorem block_size (ha : 0 < α) (b l : ℕ) :
    |((preimageBlock b l α).card:ℝ) - l/α| ≤ 1 := by
  have hh : ⌈(b:ℝ)/α⌉₊ ≤ ⌈((b:ℝ)+l)/α⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ha.le)
  rw [preimageBlock,Nat.card_Ico,Nat.cast_sub hh]
  have ha1 := Nat.le_ceil ((b:ℝ)/α)
  have ha2 := Nat.ceil_lt_add_one (show 0 ≤ (b:ℝ)/α by positivity)
  have hb1 := Nat.le_ceil (((b:ℝ)+l)/α)
  have hb2 := Nat.ceil_lt_add_one (show 0 ≤ ((b:ℝ)+l)/α by positivity)
  have he : ((b:ℝ)+l)/α = b/α + l/α := by ring
  exact abs_le.mpr (by constructor <;> linarith only [ha1,ha2,hb1,hb2,he])

def blockMean (b l : ℕ) (α : ℝ) (f : ℕ → ℝ) :=
  (∑ i ∈ preimageBlock b l α, f i) / l

theorem block_ratio (ha : 98/100 ≤ α) (hl : 0 < l) (ht : τ ≤ 1/1000)
    (hh : 1/(l:ℝ) ≤ 4*τ) (b : ℕ) :
    |((preimageBlock b l α).card:ℝ)/l - 1/α| ≤ 4*τ ∧
    ((preimageBlock b l α).card:ℝ)/l ≤ 6/5 := by
  have hp : 0 < α := by linarith
  have hx := block_size hp b l
  have he : |((preimageBlock b l α).card:ℝ)/l - 1/α| ≤ 4*τ := by
    rw [show ((preimageBlock b l α).card:ℝ)/l - 1/α =
      (((preimageBlock b l α).card:ℝ)-l/α)/l by rw [sub_div]; field_simp; ring,abs_div,
      abs_of_pos (show 0 < (l:ℝ) by positivity)]
    exact (div_le_div_of_nonneg_right hx (by positivity)).trans hh
  have hi : 1/α ≤ 11/10 := (div_le_iff₀ hp).mpr (by linarith)
  exact ⟨he,by linarith only [hi,(abs_le.mp he).2,ht]⟩

theorem block_upper (ha : 98/100 ≤ α) (hl : 0 < l) (ht : τ ≤ 1/1000)
    (hh : 1/(l:ℝ) ≤ 4*τ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (f : ℕ → ℝ) (hf : ∀ i ∈ preimageBlock b l α, f i ≤ c+5*τ) :
    blockMean b l α f ≤ c/α + 10*τ := by
  obtain ⟨he,hu⟩ := block_ratio ha hl ht hh b
  have hp : 0 ≤ τ := by linarith only [hh,show 0 ≤ 1/(l:ℝ) by positivity]
  have hs := sum_le_sum hf
  rw [sum_const,nsmul_eq_mul] at hs
  refine (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ (l:ℝ))).trans ?_
  rw [mul_div_right_comm,show c/α = (1/α)*c by ring]
  linarith only [mul_le_mul_of_nonneg_right (abs_le.mp he).2 hc,
    mul_le_mul_of_nonneg_right hc' hp,mul_le_mul_of_nonneg_right hu hp]

theorem block_lower (ha : 98/100 ≤ α) (hl : 0 < l) (ht : τ ≤ 1/1000)
    (hh : 1/(l:ℝ) ≤ 4*τ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (f : ℕ → ℝ) (hf : ∀ i ∈ preimageBlock b l α, c-5*τ ≤ f i) :
    c/α - 10*τ ≤ blockMean b l α f := by
  obtain ⟨he,hu⟩ := block_ratio ha hl ht hh b
  have hp : 0 ≤ τ := by linarith only [hh,show 0 ≤ 1/(l:ℝ) by positivity]
  have hs := sum_le_sum hf
  rw [sum_const,nsmul_eq_mul] at hs
  refine le_trans ?_ (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ (l:ℝ)))
  rw [mul_div_right_comm,show c/α = (1/α)*c by ring]
  linarith only [mul_le_mul_of_nonneg_right (abs_le.mp he).1 hc,
    mul_le_mul_of_nonneg_right hc' hp,mul_le_mul_of_nonneg_right hu hp]

end RandomTree.Shear
