import Graceful.Scaffold

noncomputable section
namespace RandomTree.Joint
open Finset Function Screen Placement
open scoped Classical
variable {K M i w : ℕ} {e : ℝ}

def width (K : ℕ) (e : ℝ) (b : ℕ) := ⌈e^6*((K:ℝ)+b)⌉₊
def shift (e : ℝ) (t : Bool) := if t then e else 0
def baseIndex (e : ℝ) (t : Bool) (i : ℕ) := ⌊(1-shift e t)*i⌋₊
def block (K : ℕ) (e : ℝ) (t : Bool) (i : ℕ) := tile (width K e) (baseIndex e t i)
def weight (M : ℕ) (e : ℝ) (t : Bool) :=
  if t then Shear.moving e M else Shear.still e M

variable (a : Params K M e)
include a
theorem Params.kpos : 0 < (K:ℝ) := by exact_mod_cast a.kp
theorem Params.mpos : 0 < (M:ℝ) := by exact_mod_cast a.mp
theorem Params.one : e ≤ 1 := a.small.trans (by norm_num)
theorem Params.le : (K:ℝ) ≤ M :=
  a.cut.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ a.pos.le a.one))
theorem Params.sigma : e^3 ≤ 1/1000 :=
  (pow_le_pow_left₀ a.pos.le a.small 3).trans (by norm_num)
theorem Params.tau : e^6 ≤ 1/1000 :=
  (pow_le_pow_left₀ a.pos.le a.small 6).trans (by norm_num)
theorem Params.large : 1 ≤ e^6*K := by
  exact a.size.trans (mul_le_mul_of_nonneg_right
    (pow_le_of_le_one (pow_nonneg a.pos.le _) (a.tau.trans (by norm_num)) (by decide)) (by positivity))
theorem Params.larger (i : ℕ) : 1 ≤ e^6*((K:ℝ)+i) :=
  a.large.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (pow_nonneg a.pos.le _))

theorem Params.width_pos (b : ℕ) : 0 < width K e b := by
  have hu := (a.larger b).trans (Nat.le_ceil _)
  exact Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le zero_lt_one hu)

theorem Params.bounds (i : ℕ) :
    let b := start (width K e) i
    (width K e b:ℝ) ≤ 2*e^6*((K:ℝ)+i) ∧
    e^6*((K:ℝ)+i) ≤ 2*(width K e b:ℝ) ∧
    1/(width K e b:ℝ) ≤ e^6 := by
  let b := start (width K e) i
  have he := a.pos
  have hh := a.larger b
  have hx : e^6*((K:ℝ)+b) ≤ width K e b := Nat.le_ceil _
  have hu : (width K e b:ℝ) < e^6*((K:ℝ)+b)+1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨h1,h2⟩ := mem_Ico.mp (self_tile a.width_pos i)
  have hb : (b:ℝ) ≤ i := by exact_mod_cast h1
  have hi : (i:ℝ) < b+(width K e b:ℝ) := by exact_mod_cast h2
  have hp : 0 < (width K e b:ℝ) := by exact_mod_cast a.width_pos b
  refine ⟨?_,?_,(div_le_iff₀ hp).mpr ?_⟩
  · change (width K e b:ℝ) ≤ _
    linarith only [hh,hu,mul_le_mul_of_nonneg_left hb (pow_nonneg he.le 6)]
  · change _ ≤ 2*(width K e b:ℝ)
    linarith only [hx,mul_le_mul_of_nonneg_left hi.le (pow_nonneg he.le 6),
      mul_le_mul_of_nonneg_right a.tau hp.le,hp]
  change _ ≤ e^6*(width K e b:ℝ)
  linarith only [a.size,mul_le_mul_of_nonneg_left hx (pow_nonneg he.le 6),
    show 0 ≤ (e^6)^2*b by positivity]

theorem Params.cell (hi : i ≤ M) :
    Shear.Cell (start (width K e) i) (width K e (start (width K e) i)) i M (e^6) := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp (self_tile a.width_pos i)
  obtain ⟨h3,_,h4⟩ := a.bounds i
  have h5 : (K:ℝ)+i ≤ 2*M := by linarith only [a.le,Nat.cast_le (α:=ℝ) |>.mpr hi]
  exact ⟨h1,h2,a.mpos,a.tau,a.width_pos _,(div_le_iff₀ a.mpos).mpr
    (by linarith only [h3,mul_le_mul_of_nonneg_left h5 (pow_nonneg a.pos.le 6)]),
    by linarith only [h4,pow_nonneg a.pos.le 6]⟩

theorem Params.shift_range (t : Bool) : 0 ≤ shift e t ∧ shift e t ≤ 1/100 := by
  cases t
  · norm_num [shift]
  · exact ⟨a.pos.le,a.small⟩

theorem Params.block_estimate (t : Bool) (i : ℕ) :
    let S := block K e t i
    0 < S.card ∧ 1/(S.card:ℝ) ≤ e^6 ∧ e^6*((K:ℝ)+i) ≤ 5*S.card ∧
    ∀ w ∈ S, |(w:ℝ)-(1-shift e t)*i| ≤ 4*e^6*((K:ℝ)+i) := by
  let j := baseIndex e t i
  let b := start (width K e) j
  let l := width K e b
  have he := a.pos
  obtain ⟨ht,hv⟩ := a.shift_range t
  have hn : 0 ≤ (1-shift e t)*i := mul_nonneg (by linarith) (by positivity)
  have h1 : (j:ℝ) ≤ (1-shift e t)*i := Nat.floor_le hn
  have h2 : (1-shift e t)*i < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have h3 : (j:ℝ) ≤ i := by linarith only [h1,mul_nonneg ht (Nat.cast_nonneg (α:=ℝ) i)]
  have h4 : (K:ℝ)+i ≤ 2*((K:ℝ)+j) := by
    have hk : (2:ℝ) ≤ K := by linarith only [a.large,mul_le_mul_of_nonneg_right a.tau (Nat.cast_nonneg (α:=ℝ) K)]
    linarith only [hk,h2,mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) i),
      Nat.cast_nonneg (α:=ℝ) i]
  obtain ⟨hu,hl,hx⟩ := a.bounds j
  dsimp only [block]
  rw [tile_card]
  refine ⟨a.width_pos _,hx,?_,?_⟩
  · change _ ≤ 5*(l:ℝ)
    change _ ≤ 2*(l:ℝ) at hl
    linarith only [hl,mul_le_mul_of_nonneg_left h4 (pow_nonneg he.le 6),Nat.cast_nonneg (α:=ℝ) l]
  intro w hw
  obtain ⟨hj,hj'⟩ := mem_Ico.mp (self_tile a.width_pos j)
  obtain ⟨hw,hw'⟩ := mem_Ico.mp hw
  have h5 : (b:ℝ) ≤ j := by exact_mod_cast hj
  have h6 : (j:ℝ)+1 ≤ (b:ℝ)+l := by exact_mod_cast (show j+1 ≤ b+l from hj')
  have h7 : (b:ℝ) ≤ w := by exact_mod_cast hw
  have h8 : (w:ℝ) < (b:ℝ)+l := by exact_mod_cast hw'
  change (l:ℝ) ≤ _ at hu
  rw [abs_le]
  constructor <;> linarith only [h1,h2,h5,h6,h7,h8,hu,
    mul_le_mul_of_nonneg_left h3 (pow_nonneg he.le 6),a.larger i]

end RandomTree.Joint
