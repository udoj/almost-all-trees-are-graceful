import Graceful.LabelRates
import Graceful.DiffRates
import Graceful.MixtureMass

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}

variable {D T M h : ℕ} {β η : ℝ}

theorem Levels.one_overlap (J : Levels m D h j M) (x : ℕ) :
    ∑ i, mark (x < J.T i ∧ J.T i ≤ 2*x) ≤ 1 := by
  by_cases hh : ∃ i, x < J.T i ∧ J.T i ≤ 2*x
  · obtain ⟨i,hi⟩ := hh
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · exact mark_le _
    intro l _ hn
    apply no
    rcases lt_or_gt_of_ne hn with hl|hl
    · have := J.sep _ _ hl;omega
    have := J.sep _ _ hl;omega
  push_neg at hh
  rw [sum_eq_zero (fun i _ => no (by have := hh i;omega))]
  norm_num

theorem Levels.average (J : Levels m D h j M) {f : Fin M → ℝ} {c : ℝ} {x : ℕ}
    (hm : 1 ≤ β*M) (he : ∀ i, f i ≤ c-β + mark (x < J.T i ∧ J.T i ≤ 2*x)) :
    freq M f ≤ c := by
  rw [freq,div_le_iff₀ (by have := J.num;positivity)]
  apply (sum_le_sum (fun i _ => he i)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  linarith only [hm,J.one_overlap x]

variable {G : SimpleGraph (V m)} {z : V m} {Λ : Layout G z k r s b K t}
    {W : FixedPart Λ n}

structure Fits (Λ : Layout G z k r s b K t) (n D T : ℕ) (p : Law Hue) (β η : ℝ) : Prop where
  stars : T ≤ s-28*n
  labels : ∀ c, ratio m D T (roleCount Λ.forest.A Λ.sites.parents c) ≤ p.mass c-β
  space : 11/12 ≤ p.mass 2-β
  upper : ratio m D T (internal G Λ.forest.A).card ≤ Split.cap p
  lower : Split.cap p-η ≤ ratio m D T (internal G Λ.forest.A).card

namespace Pieces
variable (U : Pieces W) {g : Geometry m D (4+28*n) j T}

theorem level_pos (g : Geometry m D (4+28*n) j T) (f : Fits Λ n D T p β η)
    (x : V m) (c : Hue) :
    U.level p g (askPos Λ.sites.parents x c) ≤ p.mass c-β + mark (ends x < T ∧ T ≤ 2*ends x) := by
  have hs : 0 < Fintype.card (Aux W) := by rw [aux_card];have := f.stars;have := g.sep;have := g.cut;omega
  rw [decomp,star_pos _ _ _ _ _ hs]
  have h₁ := (U.plain_cost g x c).trans (f.labels c)
  by_cases hc : c = 2
  · subst c
    rw [if_pos rfl]
    have h₂ := starL_cap (P:=U.phase) (h:=4+28*n) (j:=j) (p:=p) g.width g.size x
    by_cases hx : T ≤ ends x
    · rw [starL_zero g.width g.size hx,mul_zero,add_zero]
      exact h₁.trans (le_add_of_nonneg_right (mark_nn _))
    by_cases hx' : T ≤ 2*ends x
    · rw [yes ⟨lt_of_not_ge hx,hx'⟩]
      linarith only [h₁,h₂]
    rw [U.plain_empty g _ _ (lt_of_not_ge hx'),zero_add]
    exact (h₂.trans f.space).trans (le_add_of_nonneg_right (mark_nn _))
  rw [if_neg hc,add_zero]
  exact h₁.trans (le_add_of_nonneg_right (mark_nn _))

theorem star_side (g : Geometry m D (4+28*n) j T) (hs : 0 < Fintype.card (Aux W))
    (_hd : d ≤ m) (hk : m-d < T) :
    U.level p g (askDiff G d) = 2*D*∑ side, starD m D (4+28*n) j T d g.width U.phase side p := by
  rw [decomp,U.right_edges g d p hs,U.left_edges,forest_zero g.width.pos hk,mul_zero,zero_add]

theorem forest_side (g : Geometry m D (4+28*n) j T) (hs : 0 < Fintype.card (Aux W))
    (hk : T ≤ m-d) :
    U.level p g (askDiff G d) = ((internal G Λ.forest.A).card:ℝ)/(plain m D T).card *
      forestD m D T d g.width.pos := by
  rw [decomp,U.left_edges,U.right_edges g d p hs,sum_eq_zero (fun s _ =>
    star_zero g.width g.size hk U.phase s p),mul_zero,add_zero]

theorem twice_star (hD : Width D) (c : ℝ) :
    2*D * ∑ _s : Bool, c*(1/(↑(4*D:ℕ):ℝ)) = c := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD.pos
  rw [Fintype.sum_bool]
  push_cast
  field_simp
  ring

theorem level_diffs (g : Geometry m D (4+28*n) j T) (f : Fits Λ n D T p β η)
    (hd : d ≤ m) :
    U.level p g (askDiff G d) ≤ Split.capacity p m j d := by
  have hs : 0 < Fintype.card (Aux W) := by rw [aux_card];have := f.stars;have := g.sep;have := g.cut;omega
  have hj : j ≤ m := by have := g.cut;have := g.size;omega
  rw [factor_eq p hj hd]
  rcases lt_or_ge (m-d) T with hk|hk
  · rw [U.star_side g hs hd hk]
    exact (mul_le_mul_of_nonneg_left (sum_le_sum fun side _ =>
      star_cap (h:=4+28*n) g.width g.size hd U.phase side p) (by positivity : 0 ≤ 2*(D:ℝ))).trans_eq
        (twice_star g.width _)
  rw [U.forest_side g hs hk,factorAt,if_neg (by have := g.cut;omega)]
  refine (mul_le_mul_of_nonneg_left (forest_cap g.width.pos hd T) (by positivity :
    0 ≤ ((internal G Λ.forest.A).card:ℝ)/(plain m D T).card)).trans ?_
  rw [div_mul_div_comm,mul_one]
  exact f.upper

theorem level_nn (g : Geometry m D (4+28*n) j T) (p : Law Hue) (d : ℕ) :
    0 ≤ U.level p g (askDiff G d) := by
  unfold level askDiff countAt mean
  exact sum_nonneg fun _ _ => mul_nonneg (U.cpos _ _)
    (sum_nonneg fun _ _ => mul_nonneg (Law.pos _ _) (sum_nonneg fun _ _ => mark_nn _))

end Pieces

end RandomTree.Supply.Box
