import Graceful.Rows

/-! A partition of the nonnegative offsets into consecutive blocks.
A block may extend past the end of the interval. Both input masses
vanish before an occupied block reaches the end. -/
noncomputable section
namespace RandomTree.Joint
open Finset Function Filter Screen Placement
open scoped Classical Topology

def start (L : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if j+1 < start L j + L (start L j) then start L j else j+1

def tile (L : ℕ → ℕ) (j : ℕ) := Ico (start L j) (start L j + L (start L j))
variable {L : ℕ → ℕ} {i j : ℕ}

theorem self_tile (h : ∀ b, 0 < L b) (j : ℕ) : j ∈ tile L j := by
  simp only [tile,mem_Ico]
  induction j with
  | zero => simp [start,h]
  | succ j ih =>
    rw [start]
    split
    · omega
    exact ⟨le_rfl,Nat.lt_add_of_pos_right (h _)⟩

theorem constant_start (h : ∀ b, 0 < L b) (hj : j ∈ tile L i) : start L j = start L i := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hj
  clear hj
  obtain ⟨h3,h4⟩ := mem_Ico.mp (self_tile h i)
  rcases le_total i j with ht|ht
  · induction j, ht using Nat.le_induction with
    | base => rfl
    | succ n _ ih =>
      have he := ih (by omega) (by omega)
      rw [start,he,if_pos h2]
  induction i, ht using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    rw [start] at h1 h2 ⊢
    split at h1
    next hh =>
      rw [if_pos hh] at h2 ⊢
      obtain ⟨hu,hv⟩ := mem_Ico.mp (self_tile h n)
      exact ih h1 h2 hu hv
    omega

theorem in_tile (h : ∀ b, 0 < L b) : j ∈ tile L i ↔ start L j = start L i := by
  refine ⟨constant_start h,fun he => ?_⟩
  unfold tile
  rw [← he]
  exact self_tile h j

theorem tile_card (L : ℕ → ℕ) (i : ℕ) : (tile L i).card = L (start L i) := by
  simp [tile,Nat.card_Ico]

structure Params (K M : ℕ) (e : ℝ) : Prop where
  pos : 0 < e
  small : e ≤ 1/100
  kp : 1 ≤ K
  mp : 1 ≤ M
  size : 1 ≤ (e^6)^2*K
  cut : (K:ℝ) ≤ e^2*M

variable {K M : ℕ} {e : ℝ}

theorem eventual_params {ξ : ℝ} (he : 0 < e) (he' : e ≤ 1/100)
    (hx : 0 < ξ) (hx' : ξ ≤ e^2/4) :
    ∀ᶠ n : ℕ in atTop, ∃ M, n = cutoff n ξ + M + 1 ∧ Params (cutoff n ξ) M e := by
  have hf := (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hh := (hf.const_mul_atTop (show 0 < (e^6)^2*ξ by positivity)).eventually
    (eventually_ge_atTop (1+(e^6)^2*ξ))
  have ht := (hf.const_mul_atTop (show 0 < e^2 by positivity)).eventually
    (eventually_ge_atTop (4+e^2))
  filter_upwards [hh,ht,eventually_ge_atTop 4] with n h1 h2 hn
  let k := cutoff n ξ
  change 1+(e^6)^2*ξ ≤ (e^6)^2*ξ*n at h1
  change 4+e^2 ≤ e^2*n at h2
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hu : ξ*((n:ℝ)-1) ≤ k := Nat.le_ceil _
  have hv : (k:ℝ) < ξ*((n:ℝ)-1)+1 :=
    Nat.ceil_lt_add_one (mul_nonneg hx.le (by linarith))
  have ha : 1 ≤ (e^6)^2*k := by
    linarith only [h1,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (e^6)^2)]
  have hk : (1:ℕ) ≤ k := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le
    (mul_pos hx (by linarith)) hu)
  have hb : 2*(k:ℝ) ≤ e^2*((n:ℝ)-1) := by
    linarith only [h2,hv,mul_le_mul_of_nonneg_right hx' (by linarith : 0 ≤ (n:ℝ)-1)]
  have hc : 2*(k:ℝ) ≤ (n:ℝ)-1 :=
    hb.trans (mul_le_of_le_one_left (by linarith) (by nlinarith))
  have hd : 2*k+1 ≤ n := by exact_mod_cast (show 2*(k:ℝ)+1 ≤ n by linarith)
  refine ⟨n-1-k,by change n = k+_+1;omega,he,he',hk,by omega,ha,?_⟩
  rw [Nat.cast_sub (by omega : k ≤ n-1),Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  change (k:ℝ) ≤ _
  linarith only [hb,mul_le_mul_of_nonneg_left hc (sq_nonneg e)]

end RandomTree.Joint
