import Graceful.LevelCapacity

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}

variable {D T H h : ℕ} {β η : ℝ}
def band (m D x : ℕ) := Icc (m-x-40*D) (m+40*D-x)
def exceptions (m D h j T : ℕ) := band m D h ∪ band m D (3*h) ∪ band m D j ∪ band m D T

theorem outside (hd : d ≤ m) (hk : h ≤ m-d) (he : d ∉ exceptions m D h j T) :
    clear D h j T (m-d) ∨ T+5*D ≤ m-d := by
  simp only [exceptions,mem_union,band,mem_Icc] at he
  unfold clear
  omega

theorem bad_size (hD : Width D) (m h j T) : (exceptions m D h j T).card ≤ 400*D := by
  have hh (x) : (band m D x).card ≤ 100*D := by
    rw [band,Nat.card_Icc];have := hD.big;omega
  unfold exceptions
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (hh j))) (hh T)).trans ?_
  have := hh h;have := hh (3*h);omega

theorem from_outside {f : ℕ → ℝ} {D : ℕ} {A E : Finset ℕ} {c : ℝ}
    (hc : c ≤ 1) (hn : ∀ d, 0 ≤ f d) (he : E.card ≤ 400*D)
    (h : ∀ d ∈ A, d ∉ E → c ≤ f d) : c*A.card-400*D ≤ ∑ d ∈ A, f d := by
  have hh (d) (hd : d ∈ A) : c ≤ f d + mark (d ∈ E) := by
    by_cases hm : d ∈ E
    · rw [yes hm];linarith only [hc,hn d]
    rw [no hm,add_zero];exact h d hd hm
  have hs := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at hs
  have hb : ∑ d ∈ A, mark (d ∈ E) ≤ 400*(D:ℝ) := by
    have eq (i : ℕ) : mark (i ∈ E) = if i ∈ E then 1 else 0 := by by_cases h : i ∈ E <;> simp [mark,h]
    simp_rw [eq]
    rw [sum_boole]
    exact_mod_cast (card_le_card (show A.filter (fun d => d ∈ E) ⊆ E from
      fun i hi => (mem_filter.mp hi).2)).trans he
  linarith only [hs,hb]

variable {G : SimpleGraph (V m)} {z : V m} {Λ : Layout G z k r s b K t}
    {W : FixedPart Λ n}
variable {D T M : ℕ} {ε : ℝ}
namespace Pieces
variable (U : Pieces W)

theorem level_lower (g : Geometry m D (4+28*n) j T) (f : Fits Λ n D T p β η)
    (hd : d ≤ m) (hd' : 0 < d) (hk : 4+28*n ≤ m-d)
    (he : d ∉ exceptions m D (4+28*n) j T) (hη : 0 ≤ η) :
    (if m-d < j then 1 else Split.cap p-η) ≤ U.level p g (askDiff G d) := by
  have hs : 0 < Fintype.card (Aux W) := by rw [aux_card];have := f.stars;have := g.sep;have := g.cut;omega
  have ht := g.cut
  have ht' := g.width.pos
  rcases outside hd hk he with hc|hc
  · have hu : m-d < T := by unfold clear at hc;omega
    rw [U.star_side g hs hd hu,sum_congr rfl (fun s _ => star_exact g.width g.size hd hc U.phase s p),
      twice_star g.width,factorAt]
    split <;> linarith
  have hu : T ≤ m-d := by omega
  rw [U.forest_side g hs hu,forest_exact g.width.pos hd' hc,if_neg (by omega),div_mul_div_comm,mul_one]
  exact f.lower

theorem level_interval (g : Geometry m D (4+28*n) j T) (f : Fits Λ n D T p β η)
    (hη : 0 ≤ η) (A : Finset ℕ) (c : ℝ) (hc : c ≤ 1)
    (h : ∀ d ∈ A, d ≤ m ∧ 0 < d ∧ 4+28*n ≤ m-d ∧ c ≤ if m-d < j then 1 else Split.cap p-η) :
    c*A.card-400*D ≤ ∑ d ∈ A, U.level p g (askDiff G d) := by
  apply from_outside hc (U.level_nn g p) (bad_size g.width m (4+28*n) j T)
  intro d hd he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h d hd
  exact h₄.trans (U.level_lower g f h₁ h₂ h₃ he hη)

theorem mix_interval (J : Levels m D (4+28*n) j M) (hs : ∀ i, Fits Λ n D (J.T i) p β η)
    (hη : 0 ≤ η) (he : ε ≤ 1) (A : Finset ℕ) (c : ℝ) (hc : c ≤ 1)
    (h : ∀ d ∈ A, d ≤ m ∧ 0 < d ∧ 4+28*n ≤ m-d ∧ c ≤ if m-d < j then 1 else Split.cap p-η) :
    (1-ε)*(c*A.card-400*D) ≤ ∑ d ∈ A, U.mixture p J ε (askDiff G d) := by
  unfold mixture freq
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr he)
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm,← div_eq_mul_inv]
  exact le_freq J.num fun i => U.level_interval (J.geom i) (hs i) hη A c hc h

end Pieces

end RandomTree.Supply.Box
