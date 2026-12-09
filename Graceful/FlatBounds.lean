import Graceful.FlatLoad

/-! Normalization by N² avoids the finite-size correction for the
two label marginals. Here N is the number of vertices. -/
noncomputable section
namespace RandomTree.Screen
open Finset Function Slot Placement
open scoped Classical
variable {N K d : ℕ} {ε : ℝ}

structure FlatRange (N K : ℕ) (ε : ℝ) : Prop where
  hn : 2 ≤ N
  hk : 2 ≤ K
  small : 2*(K:ℝ)+5 ≤ ε*N
  he : 0 < ε
  tiny : ε ≤ 1/100

theorem FlatRange.width (h : FlatRange N K ε) : 2*K+5 ≤ N := by
  have hw := h.small.trans (mul_le_of_le_one_left (Nat.cast_nonneg N)
    (h.tiny.trans (by norm_num)))
  exact_mod_cast hw

theorem FlatRange.mass (h : FlatRange N K ε) :
    ((N:ℝ)-1)*(ε/2-2*ε^2) ≤ ∑ z : Triple N, flat K ε z := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast h.hn
  have hp : 0 < (N:ℝ) := by linarith
  have he := h.he
  let t := 2*(K:ℝ)+5
  refine le_trans ?_ (flat_total h.he h.width)
  calc
    _ ≤ ε*N/2 - ε*t := by
      linarith only [he,mul_le_mul_of_nonneg_left h.small he.le,
        mul_le_mul_of_nonneg_right hn (sq_nonneg ε)]
    _ = ((N:ℝ)^2-2*N*t)*ε/(2*N) := by field_simp; ring
    _ ≤ ((N:ℝ)-t)^2*ε/(2*N) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg t]) he.le) (by positivity)
    _ = _ := by unfold atom t;field_simp;ring

def linear (N d : ℕ) (ε : ℝ) := 2*ε*((N:ℝ)-d)/N

theorem FlatRange.edge (h : FlatRange N K ε) (hd : 1 ≤ d) (hk : d ≤ N-1-K) :
    linear N d ε - 2*ε^2 ≤ raw (flat K ε) (diff d : Slot N) ∧
    raw (flat K ε) (diff d : Slot N) ≤ linear N d ε := by
  have hn : 0 < N := by have := h.hn;omega
  have hp : 0 < (N:ℝ) := by positivity
  have hd' : (d:ℝ) ≤ N := by exact_mod_cast (show d ≤ N by omega)
  have he := h.he
  obtain ⟨hlo,hhi⟩ := diff_window h.he hd hk
  refine ⟨le_trans ?_ hlo, hhi.trans_eq (by unfold linear atom;field_simp;ring)⟩
  let t := 2*(K:ℝ)+5
  have hx : ((N:ℝ)-d)*t ≤ N*(ε*N) :=
    mul_le_mul (sub_le_self _ (by positivity)) h.small (by unfold t;positivity) hp.le
  calc
    _ ≤ linear N d ε - 2*ε*((N:ℝ)-d)*t/(N:ℝ)^2 := by
      apply sub_le_sub_left
      rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hx he.le]
    _ = _ := by unfold linear atom t;field_simp;ring

theorem FlatRange.size (h : FlatRange N K ε) : ((domain N K).card:ℝ) ≤ 3*((N:ℝ)-1) := by
  have hu : (domain N K).card ≤ 3*(N-1) := by
    have hc := (card_union_le (univ.image parent ∪ univ.image pos)
      ((Icc 1 (N-1-K)).image (diff (N:=N)))).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
        card_image_le)
    simp only [card_univ,Fintype.card_fin,Nat.card_Icc] at hc
    unfold domain
    have := h.width
    have := h.hk
    omega
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hu
  rw [Nat.cast_mul,Nat.cast_sub (by have := h.hn;omega)] at ht
  norm_num at ht
  exact ht

theorem FlatRange.lower (h : FlatRange N K ε) (z : Triple N)
    (hz : Injective (index z)) (hs : slots z ⊆ domain N K) :
    ε*((N:ℝ)-1)/(2*((N:ℝ)-1+1)^3) ≤ flat K ε z := by
  have hn : 0 < N := Nat.zero_lt_of_lt h.hn
  rw [flat,if_pos ((cube_iff _).mpr ⟨hz,hs⟩),atom,sub_add_cancel,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show 0 ≤ ε*(N:ℝ)^2 from mul_nonneg h.he.le (sq_nonneg _)]

theorem FlatRange.bound (h : FlatRange N K ε) (z : Triple N) :
    |flat K ε z| ≤ ε/(2*((N:ℝ)-1)^2) := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast h.hn
  rw [abs_of_nonneg (flat_nn h.he z)]
  apply (flat_le h.he z).trans
  unfold atom
  have hp : 0 < (N:ℝ)-1 := by linarith
  exact div_le_div_of_nonneg_left h.he.le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (by linarith) _) (by norm_num))

theorem domain_live {z : Triple N} (h : slots z ⊆ domain N K) (r : Role) :
    live K (index z r) := by
  have hr := h (show entry z r ∈ slots z from mem_image_of_mem _ (mem_univ _))
  fin_cases r
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · have ht := diff_domain.mp hr
    change 1 ≤ distLabel z.1 z.2.1 ∧ distLabel z.1 z.2.1 ≤ N-1-K at ht
    exact Or.inr ⟨ht.1,show K ≤ N-1-distLabel z.1 z.2.1 by omega⟩
  have ht := diff_domain.mp hr
  change 1 ≤ distLabel z.2.1 z.2.2 ∧ distLabel z.2.1 z.2.2 ≤ N-1-K at ht
  exact Or.inr ⟨ht.1,show K ≤ N-1-distLabel z.2.1 z.2.2 by omega⟩

end RandomTree.Screen
