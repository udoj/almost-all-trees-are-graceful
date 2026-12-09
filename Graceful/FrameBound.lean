import Graceful.Frames

noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Colour Slot Real Filter
open scoped Classical Topology
variable {N : ℕ} {hn : 0 < N} {p : Law Hue} {q : ℝ}

def allowance (q : ℝ) (N : ℕ) := ⌊q^5*N/2000⌋₊
def exponent (q : ℝ) := (q^5/400)^2/100

theorem row_mean (hN : 200 ≤ N) (hq : 0 < q) (hp : ∀ i, q ≤ p.mass i)
    {S : Row N → Finset (Slot N)} (h : Light hn S 5) :
    q^5*N/200 ≤ forecast (fun _ => p) (check hn S) := by
  have hq' : q ≤ 1 := (hp 1).trans ((single_le_sum (f:=p.mass) (fun i _ => p.pos i)
    (mem_univ 1)).trans p.total.le)
  have hs : (N:ℝ) ≤ 200*((N/100:ℕ):ℝ) := by exact_mod_cast (show N ≤ 200*(N/100) by omega)
  have hh : q^5*N/200 ≤ (∑ _ : Row N, q^5) := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Row]
    linarith only [mul_le_mul_of_nonneg_left hs (pow_nonneg hq.le 5)]
  apply hh.trans
  apply sum_le_sum
  intro t _
  simp only [check,one_mul]
  have hh' := card_image_le (s:=S t) (f:=draw hn)
  apply le_trans (pow_le_pow_of_le_one hq.le hq' (hh'.trans (h.1 t)))
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => hq.le) fun _ _ => hp _

theorem all_samples {I : Type} [Fintype I] (hN : 200 ≤ N)
    (hq : 0 < q) (hp : ∀ i, q ≤ p.mass i) (P : I → Task N) (h : ∀ i, Samples hn (P i)) :
    prob (product fun _ : Draw N => p) (fun y => ¬ ∀ i, Enough hn (P i) (allowance q N) y) ≤
      (Fintype.card I:ℝ)*2*exp (-(exponent q*N)) := by
  choose S hs using h
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  let T := fun i => check hn (S i)
  let L : ℝ := 2*N
  let δ := q^5*(N:ℝ)/400
  have hl : 0 < L := by dsimp [L];positivity
  have h₁ : (Fintype.card (Draw N):ℝ) ≤ L := by simp [Draw,L]
  have h₂ (i : I) (j : Draw N) : exposure (T i) j ≤ (5*L)/L := by
    rw [mul_div_cancel_right₀ _ hl.ne']
    exact row_exposure (hs i).1 j
  have ha := Restricted.failure_tests (fun _ => p) T hl h₁ (by positivity) h₂
    (show 0 < δ by unfold δ;positivity)
  have he : -(δ^2)*L/(2*(5*L)^2) = -(exponent q*N) := by
    unfold exponent δ L
    field_simp
    ring
  rw [he] at ha
  refine le_trans ?_ ha
  unfold prob
  apply mono
  intro y
  split
  next hh =>
    have hm : ¬ Accurate (fun _ => p) T (fun _ => δ) y := by
      intro hg
      apply hh
      intro i
      refine rows_survive (hs i).1 (hs i).2 ?_
      have hl' := (abs_lt.mp (hg i)).1
      have hf := row_mean hN hq hp (hs i).1
      have hh' : (allowance q N:ℝ) ≤ q^5*N/2000 := Nat.floor_le (by positivity)
      dsimp only [T,δ] at hl'
      linarith only [hf,hl',hh']
    rw [if_pos hm]
  split <;> norm_num

theorem sample_limit (hq : 0 < q) :
    Tendsto (fun n : ℕ => (8:ℝ)*n*n*2*exp (-(exponent q*n))) atTop (𝓝 0) := by
  have hc : 0 < exponent q := by unfold exponent;positivity
  have ht := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul (16/(exponent q)^2)
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro n
  simp only [comp_apply]
  field_simp
  ring

end RandomTree.Reserve
