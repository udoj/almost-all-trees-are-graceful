import Graceful.Requests

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

variable {S : Finset ℕ} {F : ℕ → Slots m}
variable (a : Requests K L r S F) (b : Size m K q ξ p)
include a b

theorem Requests.edit {D : Finset (Index m)}
    (hd : SparseEdits K (tolerance q (accuracy q)) D) :
    ∑ u ∈ D, exposure (check S F) u ≤ 20*(q^4/10^8)*L := by
  have hh : ∑ u ∈ D, exposure (check S F) u =
      ∑ u ∈ editsAt K L D, exposure (check S F) u := by
    symm
    apply sum_subset (filter_subset _ _)
    intro u hu hn
    exact a.zero (fun h => hn (mem_filter.mpr ⟨hu,h⟩))
  rw [hh]
  refine (sum_le_sum (g:=fun _ => (4:ℝ)) (fun u _ => a.bound u)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith only [hd.ends L a.lo,mul_le_mul_of_nonneg_right b.sparse (Nat.cast_nonneg (α:=ℝ) L)]

theorem Requests.reliable :
    Risk p K q ξ 1 (fun U => q^r*S.card - q^4*L/1000 ≤ (kept S F U).card) := by
  let T := fun _ : Unit => check S F
  let A := 2*((m:ℝ)+1)
  let δ := q^4*ξ/10000*m
  have hq := b.positive
  have hξ := b.frac
  have hm := b.mpos
  have ha : 0 < A := by unfold A; positivity
  have hc : (Fintype.card (Index m):ℝ) ≤ A := by simp [Index,Draw,A]
  have hh : ∀ j u, exposure (T j) u ≤ 4*A/A := fun _ u => by
    rw [mul_div_cancel_right₀ _ ha.ne']; exact a.bound u
  have ht := Restricted.failure_tests (fun _ => p) T ha hc (by positivity) hh
    (show 0 < δ by unfold δ; positivity)
  have hu : -(δ^2)*A/(2*(4*A)^2) ≤ -(rate q ξ*m) := by
    have hx : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by have := b.N;omega)
    rw [div_le_iff₀ (by positivity)]
    have hy : A ≤ 4*(m:ℝ) := by unfold A;linarith only [hx]
    have hr := mul_le_mul_of_nonneg_left hy
      (show 0 ≤ (q^4*ξ/10000)^2*m*A by positivity)
    unfold rate δ
    linarith only [hr,show 0 ≤ (q^4*ξ/10000)^2*m^2*A by positivity]
  unfold Risk
  refine le_trans ?_ (ht.trans ?_)
  · apply prob_le
    rintro x ⟨U,⟨_,hn,y,D,hy,he,hd⟩,hu'⟩ hx
    have hb := (abs_lt.mp (hx ())).1
    dsimp only [T] at hb
    have hz := (abs_le.mp ((edits (changes_score (check S F)) x y D he).trans (a.edit b hd))).1
    have hk : ξ*m ≤ L := b.lower.trans (by exact_mod_cast a.lo)
    apply hu'
    unfold δ at hb
    linarith only [hb,hz,a.survivors hy,a.forecast b,
      mul_le_mul_of_nonneg_left hk (pow_nonneg hq.le 4),
      mul_nonneg (pow_nonneg hq.le 4) (Nat.cast_nonneg (α:=ℝ) L)]
  simp only [Fintype.card_unit,Nat.cast_one,one_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) (by norm_num)

theorem Requests.plenty (hs : L ≤ 40*S.card) :
    Risk p K q ξ 1 (fun U => q^r*L/50 ≤ (kept S F U).card) := by
  refine (a.reliable b).weaken (fun U hu => le_trans ?_ hu)
  have h : (L:ℝ) ≤ 40*S.card := by exact_mod_cast hs
  have hp := b.positive
  linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hp.le r),
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le b.qle a.hi)
      (Nat.cast_nonneg (α:=ℝ) L),show 0 ≤ q^r*L by positivity]

end RandomTree.Supply
