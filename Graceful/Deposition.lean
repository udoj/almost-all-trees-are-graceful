import Graceful.BlockMass

noncomputable section
namespace RandomTree.Shear
open Finset
open scoped Classical
variable {b l w : ℕ} {M ε τ z : ℝ}

def deposited (b l w : ℕ) (M ε : ℝ) :=
  blockMean b l 1 (still ε M) + blockMean b l (1-ε) (moving ε M) +
    (still ε M w + moving ε M w)

theorem tip_div (he : 0 < ε) (he' : ε ≤ 1/100) (z : ℝ) :
    tip ε z / (1-ε) = max (affine (-ε) z) 0 := by
  have hp : 0 < 1-ε := by linarith
  unfold tip affine
  rw [← sub_eq_add_neg,← max_div_div_right hp.le,zero_div]
  congr 1
  field_simp
  ring_nf
  simp

theorem Cell.deposition (h : Cell b l w M τ)
    (he : 0 < ε) (he' : ε ≤ 1/100) (hz : (w:ℝ)/M ≤ 1) :
    deposited b l w M ε ≤ 2+ε*(1-2*(w/M))+16*ε^2+20*τ ∧
    ((w:ℝ)/M ≤ 1/4 → 2+ε*(1-2*(w/M))-16*ε^2-20*τ ≤ deposited b l w M ε) := by
  have h0 : 0 ≤ (w:ℝ)/M := div_nonneg (by positivity) h.pos.le
  obtain ⟨ha,hb⟩ := h.stationary_mean he he' hz
  obtain ⟨hc,hd⟩ := h.moving_mean he he'
  rw [tip_div he he'] at hc hd
  have hm : still ε M w + moving ε M w ≤ 1 := by
    unfold still moving stationary
    split <;> split <;> linarith [min_le_left ((w:ℝ)/M) (1-4*ε)]
  have hup := envelope_upper (h:=ε) (x:=(w:ℝ)/M) (t:=-ε) ⟨he.le,by linarith⟩
    ⟨h0,hz⟩ (by rw [abs_neg,abs_of_pos he];linarith)
  unfold cap at ha hb
  unfold deposited
  constructor
  · linarith only [ha,hc,hm,hup]
  intro hs
  have hf : still ε M w + moving ε M w = 1 := by
    have hu : (w:ℝ)/M ≤ 1-ε^2 := by nlinarith
    rw [still,moving,stationary,if_pos hu,if_pos (by linarith : (w:ℝ)/M ≤ 1-8*ε),
      min_eq_left (by linarith)]
    ring
  have hh := (abs_le.mp (affine_remainder (t:=-ε) (x:=(w:ℝ)/M) ⟨h0,hz⟩
    (by rw [abs_neg,abs_of_pos he];linarith))).1
  have hu := hb hs
  rw [min_eq_left (by linarith : (w:ℝ)/M ≤ 1-4*ε)] at hu
  linarith only [hf,hh,hu,hd hs,le_max_left (affine (-ε) ((w:ℝ)/M)) 0,sq_nonneg ε]

end RandomTree.Shear
