import Graceful.BlockAverage

noncomputable section
namespace RandomTree.Shear
open Finset
open scoped Classical
variable {b l w : ℕ} {α M ε τ z : ℝ}

def still (ε M : ℝ) (i : ℕ) := stationary ε (i/M)
def moving (ε M : ℝ) (i : ℕ) := if (i:ℝ)/M ≤ 1-8*ε then 1-i/M else 0
def cap (ε z : ℝ) := min z (1-4*ε)
def tip (ε z : ℝ) := max (1-z/(1-ε)) 0

structure Cell (b l w : ℕ) (M τ : ℝ) : Prop where
  left : b ≤ w
  right : w < b+l
  pos : 0 < M
  tiny : τ ≤ 1/1000
  size : 0 < l
  width : (l:ℝ)/M ≤ 4*τ
  inverse : 1/(l:ℝ) ≤ 4*τ

theorem Cell.nn (h : Cell b l w M τ) : 0 ≤ τ := by
  linarith only [h.width,show 0 ≤ (l:ℝ)/M from div_nonneg (by positivity) h.pos.le]

theorem Cell.close (h : Cell b l w M τ) (ha : 0 < α) {i : ℕ}
    (hi : i ∈ preimageBlock b l α) : |α*((i:ℝ)/M)-w/M| ≤ 4*τ := by
  obtain ⟨hlo,hhi⟩ := (mem_preimage ha).mp hi
  have h1 := (Nat.le_floor_iff (by positivity : 0 ≤ α*i)).mp hlo
  have h2 := (Nat.floor_lt (by positivity : 0 ≤ α*i)).mp hhi
  push_cast at h2
  have h3 : (b:ℝ) ≤ w := by exact_mod_cast h.left
  have h4 : (w:ℝ) < b+l := by exact_mod_cast h.right
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos h.pos]
  apply le_trans _ h.width
  apply div_le_div_of_nonneg_right _ h.pos.le
  exact abs_le.mpr (by constructor <;> linarith)

theorem Cell.stationary_mean (h : Cell b l w M τ)
    (he : 0 < ε) (he' : ε ≤ 1/100) (hz : (w:ℝ)/M ≤ 1) :
    blockMean b l 1 (still ε M) ≤ cap ε (w/M)+10*τ ∧
    ((w:ℝ)/M ≤ 1/4 → cap ε (w/M)-10*τ ≤ blockMean b l 1 (still ε M)) := by
  have hx : 0 ≤ (w:ℝ)/M := div_nonneg (by positivity) h.pos.le
  have hc : 0 ≤ cap ε (w/M) := le_min hx (by linarith)
  have hc' : cap ε (w/M) ≤ 1 := (min_le_left _ _).trans hz
  have ha : (98:ℝ)/100 ≤ 1 := by norm_num
  have hr : cap ε (w/M)/1 = cap ε (w/M) := div_one _
  constructor
  · refine (block_upper ha h.size h.tiny h.inverse hc hc' _ ?_).trans_eq (by rw [hr])
    intro i hi
    have hd := (abs_le.mp (h.close zero_lt_one hi)).2
    unfold still stationary
    split
    · unfold cap
      rw [← min_add_add_right]
      exact min_le_min (by linarith only [hd,h.nn]) (by linarith only [h.nn])
    linarith only [hc,h.nn]
  intro hlow
  apply le_trans _ (block_lower ha h.size h.tiny h.inverse hc hc' _ ?_)
  · rw [hr]
  intro i hi
  obtain ⟨hl,hu⟩ := abs_le.mp (h.close zero_lt_one hi)
  have hs : (i:ℝ)/M ≤ 1/2 := by linarith only [hu,hlow,h.tiny]
  have he0 : (i:ℝ)/M ≤ 1-ε^2 := by nlinarith
  rw [still,stationary,if_pos he0,min_eq_left (by linarith : (i:ℝ)/M ≤ 1-4*ε)]
  unfold cap
  linarith only [min_le_left ((w:ℝ)/M) (1-4*ε),hl,h.nn]

theorem Cell.moving_mean (h : Cell b l w M τ)
    (he : 0 < ε) (he' : ε ≤ 1/100) :
    blockMean b l (1-ε) (moving ε M) ≤ tip ε (w/M)/(1-ε)+10*τ ∧
    ((w:ℝ)/M ≤ 1/4 → tip ε (w/M)/(1-ε)-10*τ ≤ blockMean b l (1-ε) (moving ε M)) := by
  have ha : 98/100 ≤ 1-ε := by linarith
  have hp : 0 < 1-ε := by linarith
  have hx : 0 ≤ (w:ℝ)/M := div_nonneg (by positivity) h.pos.le
  have hc : 0 ≤ tip ε (w/M) := le_max_right _ _
  have hc' : tip ε (w/M) ≤ 1 :=
    max_le (sub_le_self _ (div_nonneg hx hp.le)) zero_le_one
  have hd (i) (hi : i ∈ preimageBlock b l (1-ε)) :
      |(i:ℝ)/M-(w/M)/(1-ε)| ≤ 5*τ := by
    have hh := abs_le.mp (h.close hp hi)
    have ht : 4*τ ≤ 5*τ*(1-ε) := by
      linarith only [mul_le_mul_of_nonneg_right he' h.nn,h.nn]
    rw [abs_le,le_sub_comm,sub_le_comm,div_le_iff₀ hp,le_div_iff₀ hp]
    constructor <;> linarith only [hh.1,hh.2,ht]
  constructor
  · apply block_upper ha h.size h.tiny h.inverse hc hc'
    intro i hi
    unfold moving
    split
    · unfold tip
      linarith only [(abs_le.mp (hd i hi)).1,le_max_left (1-(w/M)/(1-ε)) 0]
    linarith only [hc,h.nn]
  intro hlow
  apply block_lower ha h.size h.tiny h.inverse hc hc'
  intro i hi
  have hl : ((w:ℝ)/M)/(1-ε) ≤ 1/3 := (div_le_iff₀ hp).mpr (by linarith)
  have hu := (abs_le.mp (hd i hi)).2
  have hs : (i:ℝ)/M ≤ 1-8*ε := by linarith only [hl,hu,h.tiny,he']
  rw [moving,if_pos hs,tip,max_eq_left (by linarith)]
  linarith only [hu]

end RandomTree.Shear
