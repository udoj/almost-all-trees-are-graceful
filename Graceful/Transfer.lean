import Graceful.Patterns

/-! All edited colourings and all real prices are quantified *after* the draw.
No independence of the edits or the prices from this draw is assumed. -/
noncomputable section
namespace RandomTree.Colour
open Finset Function Real
variable {I A E J : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype E] [Fintype J]

def prob {B : Type} [Fintype B] (p : Law B) (U : B → Prop) : ℝ := by
  classical
  exact mean p (fun x => if U x then 1 else 0)

theorem union_bound {B : Type} [Fintype B] (p : Law B) (U : B → Prop) (V : J → B → Prop)
    (h : ∀ x, U x → ∃ j, V j x) :
    prob p U ≤ ∑ j, prob p (V j) := by
  classical
  unfold prob
  rw [← mean_sum]
  apply mono
  intro x
  have hn (j : J) (_ : j ∈ univ) : 0 ≤ if V j x then (1:ℝ) else 0 := by split <;> norm_num
  split
  next hu =>
    obtain ⟨j,hj⟩ := h x hu
    simpa only [if_pos hj] using single_le_sum hn (mem_univ j)
  exact sum_nonneg hn

theorem positive_outcome {B : Type} [Fintype B] {p : Law B} {U : B → Prop}
    (h : prob p U < 1) : ∃ x, 0 < p.mass x ∧ ¬ U x := by
  classical
  by_contra! hf
  have he : prob p U = ∑ x, p.mass x := by
    apply sum_congr rfl
    intro x _
    rcases (p.pos x).eq_or_lt with ha|ha
    · simp [← ha]
    simp [hf x ha]
  rw [he,p.total] at h
  exact lt_irrefl _ h

variable (P : I → Law A) (T : J → Test I A E) (b t : J → ℝ)

def cost (T : Test I A E) (b t : ℝ) :=
  2 * exp (t^2 * (∑ i, exposure T i ^ 2) / 2 - t*b)

def Accurate (x : I → A) := ∀ j, |score (T j) x - forecast P (T j)| < b j

theorem simultaneous (ht : ∀ j, 0 ≤ t j) :
    prob (product P) (fun x => ¬ Accurate P T b x) ≤ ∑ j, cost (T j) (b j) (t j) := by
  classical
  let V := fun j x => b j ≤ |score (T j) x - forecast P (T j)|
  refine (union_bound _ _ V ?_).trans (sum_le_sum ?_)
  · intro x hx
    unfold Accurate at hx
    push_neg at hx
    exact hx
  intro j _
  have hh := two_sided P (changes_score (T j)) (ht j) (b j)
  rw [mean_score] at hh
  exact hh

omit [Fintype A] [DecidableEq A] [Fintype E] [Fintype J] in
theorem dot_bound {u v c : J → ℝ} [Fintype J] (g : J → ℝ) (h : ∀ j, |u j-v j| ≤ c j) :
    |(∑ j, g j * u j) - ∑ j, g j * v j| ≤ ∑ j, |g j| * c j := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

def UniformTransfer (x : I → A) :=
  ∀ (D : Finset I) (y : I → A), (∀ i ∉ D, x i = y i) → ∀ g : J → ℝ,
    |(∑ j, g j * score (T j) y) - ∑ j, g j * forecast P (T j)| ≤
      ∑ j, |g j| * (b j + ∑ i ∈ D, exposure (T j) i)

theorem after_edits {x : I → A} (h : Accurate P T b x) : UniformTransfer P T b x := by
  intro D y he g
  apply dot_bound
  intro j
  rw [add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add (edits (changes_score (T j)) x y D he) (h j).le)

theorem transfer (ht : ∀ j, 0 ≤ t j) :
    prob (product P) (fun x => ¬ UniformTransfer P T b x) ≤
      ∑ j, cost (T j) (b j) (t j) := by
  classical
  refine le_trans ?_ (simultaneous P T b t ht)
  unfold prob
  apply mono
  intro x
  by_cases hx : Accurate P T b x
  · simp [hx,after_edits P T b hx]
  simp only [hx,not_false_eq_true,if_true]
  split <;> norm_num

end RandomTree.Colour
