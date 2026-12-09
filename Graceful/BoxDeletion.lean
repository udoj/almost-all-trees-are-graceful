import Graceful.BoxFamily

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
variable {G : SimpleGraph (V m)} {z : V m} {Λ : Layout G z k r s b K t}
    {W : FixedPart Λ n} {I : Type} [Fintype I] {a : ℝ} {L : ℕ}

namespace Family
variable (B : Family W I a L)

def wt (e : B.Row) := B.weight e.val.1*(product (B.P e.val.1)).mass e.val.2
def eval (f : I → Map m → ℝ) := ∑ i, B.weight i * mean (product (B.P i)) (f i)

omit [Fintype I] in
theorem nn (e : B.Row) : 0 ≤ B.wt e := mul_nonneg (B.pos _) (Law.pos _ _)

theorem eval_mono {f g : I → Map m → ℝ} (h : ∀ i x, f i x ≤ g i x) :
    B.eval f ≤ B.eval g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Colour.mono _ (h i)) (B.pos i)

theorem eval_sum {J : Type} (s : Finset J) (f : J → I → Map m → ℝ) :
    B.eval (fun i x => ∑ j ∈ s, f j i x) = ∑ j ∈ s, B.eval (f j) := by
  unfold eval
  simp only [expect_sum,mul_sum]
  rw [sum_comm]

theorem split_sum (f : I → Map m → ℝ) :
    (∑ e : B.Row, B.wt e * f e.val.1 e.val.2) =
      B.eval (fun i x => if Prune.Valid G (B.part i) x then f i x else 0) := by
  let H (e : I × Map m) := B.weight e.1 * ((product (B.P e.1)).mass e.2 *
    (if Prune.Valid G (B.part e.1) e.2 then f e.1 e.2 else 0))
  have he : B.eval (fun i x => if Prune.Valid G (B.part i) x then f i x else 0) =
      ∑ e, H e := by simp only [Fintype.sum_prod_type,H,eval,mean,mul_sum]
  rw [he,← Fintype.sum_subtype_add_sum_subtype B.good H]
  have hz (e : {e // ¬ B.good e}) : H e.val = 0 := by
    unfold H
    split
    next h =>
      have : (product (B.P e.val.1)).mass e.val.2 = 0 := not_ne_iff.mp fun h' =>
        e.property ⟨h',h⟩
      rw [this,zero_mul,mul_zero]
    rw [mul_zero,mul_zero]
  rw [sum_eq_zero (fun e _ => hz e),add_zero]
  apply sum_congr rfl
  intro e _
  simp only [wt,H,if_pos e.property.2,mul_assoc]

theorem upper (u : B.Row → ℝ) (f : I → Map m → ℝ)
    (hn : ∀ i x, 0 ≤ f i x) (hu : ∀ e, u e ≤ f e.val.1 e.val.2) :
    ∑ e, B.wt e * u e ≤ B.eval f := by
  refine (sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hu e) (B.nn e))).trans ?_
  rw [B.split_sum f]
  exact B.eval_mono fun i x => by split <;> first | exact le_rfl | exact hn _ _

def loss (m L : ℕ) (a : ℝ) := (m+1:ℕ)*( (L:ℝ)^2*(2*a) * L)

theorem lower (hm : ∑ i, B.weight i ≤ (m+1:ℕ)) (ha : 0 ≤ a)
    (u : B.Row → ℝ) (f : I → Map m → ℝ)
    (hb : ∀ i x, f i x ≤ L) (hu : ∀ e, f e.val.1 e.val.2 = u e) :
    B.eval f ≤ (∑ e, B.wt e*u e) + loss m L a := by
  let g i x := if Prune.Valid G (B.part i) x then f i x else 0
  have he : (∑ e, B.wt e*u e) = B.eval g := by simp_rw [← hu];exact B.split_sum f
  rw [he]
  have hi (i) : mean (product (B.P i)) (f i) ≤ mean (product (B.P i)) (g i) +
      (L:ℝ)^2*(2*a)*L := by
    have hi' := ((B.spread i).invalid G (B.part i)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr (B.size i)) 2) (by positivity))
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg L)))
    rw [mul_comm _ (L:ℝ),← Colour.mul,← Colour.add]
    apply Colour.mono
    intro x
    by_cases hv : Prune.Valid G (B.part i) x
    · simp [g,hv,mark]
    simpa [g,hv,mark] using hb i x
  have hh := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (hi i) (B.pos i)
  simp only [mul_add,sum_add_distrib,← sum_mul] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (by positivity)))

def tickets (v : V m) := ∑ i, B.weight i * mark (B.token i = v)

theorem total (h : ∀ v, B.tickets v ≤ 1) : ∑ i, B.weight i ≤ (m+1:ℕ) := by
  have hh := sum_le_sum (s:=univ) fun v _ => h v
  unfold tickets at hh
  rw [sum_comm] at hh
  simpa [mark,mul_ite,V] using hh

end Family

end RandomTree.Supply.Box
