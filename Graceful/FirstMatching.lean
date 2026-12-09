import Graceful.Catalogue

/-! Apply the coloured matching theorem on a palette with deterministic
token colours. The induced law on positions and differences is unchanged. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function Placement Colour Rounding Restricted Real
open scoped Classical
variable {N K k r s b t d : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N}
    {y : Draw N → Hue} {L : Layout G z k r s b K t} {E J : Type} {p : Law Hue}

theorem paint_injective : Injective (paint (N:=N)) := by
  intro x y h
  funext i
  exact congrFun h (Sum.inr i)

theorem paint_mass (p : Law Hue) (y : Draw N → Hue) :
    (product (palette (N:=N) p)).mass (paint y) = (product fun _ => p).mass y := by
  simp [product,Resource,Fintype.prod_sum_type,palette,paint,fixed]

theorem paint_prob (p : Law Hue) (Q : (Resource N → Hue) → Prop) :
    prob (product fun _ => p) (fun y => Q (paint y)) ≤ prob (product (palette p)) Q := by
  let f := fun x : Resource N → Hue => (product (palette p)).mass x *
    (if Q x then (1:ℝ) else 0)
  have h : ∑ y, f (paint y) ≤ ∑ x, f x := by
    rw [← sum_image (g:=paint) (f:=f) (fun _ _ _ _ h => paint_injective h)]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro x _ _
    exact mul_nonneg (Law.pos _ _) (by split <;> norm_num)
  simpa only [f,paint_mass,prob,mean] using h

variable [Fintype E] [DecidableEq E] [Fintype J]

structure First (C : Catalogue L E) (p : Law Hue) (d : ℕ) (J : Type) [Fintype J] where
  w : E → ℝ
  test : J → E → ℝ
  size : J
  order : ∀ e, test size e = ((C.X e).A.card:ℝ)
  scale : ℝ
  width : ℕ
  pair : ℝ
  least : ℝ
  error : ℝ
  bound : ℝ
  pos : 0 < bound
  model : Model C.use C.want w (palette p) scale width pair least error
  range : ∀ j e, test j e ∈ Set.Icc (0:ℝ) bound
  threshold : Rounding.threshold (Fintype.card J) width (enlarged least width pair bound)
    bound error ≤ scale
  cover : (L.forest.A.card:ℝ) + 2*error*scale ≤ (∑ e, w e*test size e) + ((N/d:ℕ):ℝ)

namespace First
variable {C : Catalogue L E} (F : First C p d J)

def good (F : First C p d J) (y : Draw N → Hue) :=
  Succeeds C.use C.want F.w F.test F.scale F.error (paint y)

def failure (F : First C p d J) : ℝ :=
  ((Fintype.card (Resource N):ℝ)*Fintype.card Hue + Fintype.card J)*2*
    exp (-(F.error^2)*F.scale/(2*(enlarged F.least F.width F.pair F.bound)^2))

theorem failure_le : prob (product fun _ => p) (fun y => ¬ F.good y) ≤ F.failure :=
  (paint_prob p (fun u => ¬ Succeeds C.use C.want F.w F.test F.scale F.error u)).trans
    (restrict_and_round F.model F.pos F.range F.threshold)

def objectives (F : First C p d J) (M : Finset E) :=
  ∀ j, |(∑ e ∈ M, F.test j e) - ∑ e, F.w e*F.test j e| ≤ 2*F.error*F.scale

omit [DecidableEq E] in
theorem covers {M : Finset E} (ho : F.objectives M) :
    L.forest.A.card ≤ (∑ e ∈ M, (C.X e).A.card) + N/d := by
  have h : (L.forest.A.card:ℝ) ≤ (∑ e ∈ M, F.test F.size e) + ((N/d:ℕ):ℝ) := by
    linarith only [F.cover,(abs_le.mp (ho F.size)).1]
  simp only [F.order] at h
  exact_mod_cast h

end First
end RandomTree.Prune
