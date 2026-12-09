import Graceful.MiddleEstimate

/-! A single random colouring works for every neighbour list of size at
most K. The lists themselves need not be independent of this colouring. -/
noncomputable section
namespace RandomTree.Prune
open Finset Function Placement Colour Real Filter
open scoped Classical Topology
variable {N K : ℕ} {B : Finset (Fin N)} {p : Law Hue}

def supply (p : Law Hue) (K N : ℕ) := ⌊rate p K*N⌋₊
def decay (p : Law Hue) (K : ℕ) := (rate p K)^2 / (4*(1+2*(K:ℝ))^2)
def rich (p : Law Hue) (K : ℕ) (y : Draw N → Hue) :=
  Enough (openPos y) (openDiff y) K (supply p K N)

theorem rich_of_accurate (hp : 0 < p.mass 1) (hn : 16*(K*K+K+1) ≤ N)
    {y : Draw N → Hue}
    (hy : Accurate (fun _ => p) (fun a : Lists N K => reserveTest (decode a))
      (fun _ => rate p K * N) y) : rich p K y := by
  intro C hc
  obtain ⟨a,rfl⟩ := coded hc
  have he := (abs_lt.mp (hy a)).1
  dsimp only at he
  have ha := reserve_mean p hc hn
  have hl := reserve_score (decode a) y
  have hh : (supply p K N : ℝ) ≤ rate p K * N :=
    Nat.floor_le (mul_nonneg (rate_pos hp K).le (by positivity))
  have h : (supply p K N : ℝ) < (candidates (openPos y) (openDiff y) (decode a)).card := by
    linarith only [he,ha,hl,hh]
  exact_mod_cast h

theorem rich_failure (hp : 0 < p.mass 1) (hn : 16*(K*K+K+1) ≤ N) :
    prob (product fun _ : Draw N => p) (fun y => ¬ rich p K y) ≤
      ((N:ℝ)+1)^K * 2 * exp (-(decay p K*N)) := by
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let T := fun a : Lists N K => reserveTest (decode a)
  let L : ℝ := 2*N
  let M : ℝ := 1+2*(K:ℝ)
  have hl : 0 < L := by unfold L;positivity
  have hm : 0 < M := by unfold M;positivity
  have h₁ : (Fintype.card (Draw N):ℝ) ≤ L := by simp [Draw,L]
  have h₂ (a : Lists N K) (i : Draw N) : exposure (T a) i ≤ M*L/L := by
    rw [mul_div_cancel_right₀ _ hl.ne']
    exact reserve_exposure (decode_size a) i
  have hh := Restricted.failure_tests (fun _ => p) T hl h₁ (mul_pos hm hl) h₂
    (mul_pos (rate_pos hp K) hN)
  have h₃ : (Fintype.card (Lists N K):ℝ) = ((N:ℝ)+1)^K := by
    simp [Lists,Fintype.card_fun]
  have h₄ : -(rate p K*(N:ℝ))^2*L/(2*(M*L)^2) = -(decay p K*N) := by
    unfold decay L M
    field_simp
    ring
  rw [h₃,h₄] at hh
  refine le_trans ?_ hh
  unfold prob
  apply mono
  intro y
  split
  next h => rw [if_pos (mt (rich_of_accurate hp hn) h)]
  split <;> norm_num

theorem rich_bound_limit (hp : 0 < p.mass 1) (K : ℕ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^K * 2 * exp (-(decay p K*n))) atTop (𝓝 0) := by
  let c := decay p K
  have hc : 0 < c := by
    have h := rate_pos hp K
    unfold c decay
    positivity
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ht := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero K).comp
    (hn.const_mul_atTop hc)).const_mul (2*exp c/c^K)
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro n
  simp only [comp_apply]
  rw [show -(decay p K*(n:ℝ)) = c + -(c*(n+1)) by dsimp [c];ring,exp_add,mul_pow]
  field_simp
  ring

theorem rich_limit (hp : 0 < p.mass 1) (K : ℕ) :
    Tendsto (fun n => prob (product fun _ : Draw n => p) (fun y => ¬ rich p K y))
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x:=(0:ℝ))) (rich_bound_limit hp K)
  · filter_upwards with n
    unfold prob mean
    apply sum_nonneg
    intro y _
    exact mul_nonneg (Law.pos _ _) (by dsimp only; split <;> norm_num)
  filter_upwards [eventually_ge_atTop (16*(K*K+K+1))] with n hn
  exact rich_failure hp hn

end RandomTree.Prune
