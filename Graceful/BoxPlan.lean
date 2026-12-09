import Graceful.BoxScores

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
open Rounding Restricted Split
variable {ε A u : ℝ} {c : ℕ}
def noise (L : ℕ) (q A : ℝ) := enlarged q (L+1) (pairs L A) ((L+1:ℕ):ℝ)

def Large (m L c : ℕ) (q A ε : ℝ) :=
  threshold (Fintype.card (Tests c)) ((L+1:ℕ):ℝ) (noise L q A) ((L+1:ℕ):ℝ) ε ≤ scale m ∧
    ((Fintype.card (Resource (m+1)):ℝ)*Fintype.card Hue + Fintype.card (Tests c))*2*
      Real.exp (-(ε^2)*scale m/(2*(noise L q A)^2)) ≤ 1/4

variable {G : SimpleGraph (V m)} {z : V m} {Λ : Layout G z k r s b K t}
    {W : FixedPart Λ n} {I : Type} [Fintype I] {a : ℝ} {L : ℕ}

namespace Family
variable (B : Family W I a L)

structure Bounds (p : Law Hue) (q A ε : ℝ) (j d : ℕ) : Prop where
  nn : 0 ≤ a
  atom : ((m+1:ℕ):ℝ)*a ≤ A
  positive : 0 < ε
  small : ε ≤ 1
  rate : 0 < q
  low : q ≤ 1
  least : ∀ i, q ≤ p.mass i
  token : ∀ v, B.tickets v ≤ 1-ε
  label : ∀ x i, B.atLabel x i ≤ (1-ε)*p.mass i
  diff : ∀ x : V m, B.atDiff x.val ≤ (1-ε)*capacity p m j x.val
  size : (Λ.forest.A.card:ℝ) + need m L a ε ≤ B.vertices + (((m+1)/d:ℕ):ℝ)

variable {B}
theorem Bounds.unit (h : B.Bounds p q A ε j d) (v : V m) : B.tickets v ≤ 1 :=
  (h.token v).trans (sub_le_self _ h.positive.le)

theorem Bounds.agg (h : B.Bounds p q A ε j d) :
    Aggregate B.cat p B.wt j (scale m) (L+1) (pairs L A) q ε := by
  have hA : 0 ≤ A := by have := h.nn; exact le_trans (by positivity) h.atom
  refine ⟨?_,?_,by omega,by unfold pairs;positivity,h.positive,h.small,h.rate,h.low,
    h.least,B.rank,B.nn,fun x y hxy => (B.link_le h.unit h.nn x y hxy).trans
      (pair_cost h.nn h.atom),fun _ _ _ => rfl,B.token_le h.token,
    fun x i => (B.labels x i).trans (h.label x i),fun x => (B.differences x).trans (h.diff x)⟩
  · unfold scale;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) m]
  simp only [Resource,Draw,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  unfold scale
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) m]

def Bounds.plan (h : B.Bounds p q A ε j d) (hl : Large m L c q A ε) :
    Plan B.cat p q d j (Tests c) where
  w := B.wt
  test := B.scores j c
  size := .inl 0
  order _ := rfl
  scale := scale m
  width := L+1
  pair := pairs L A
  error := ε
  bound := ((L+1:ℕ):ℝ)
  pos := by positivity
  aggregate := h.agg
  range := B.score_range c j
  threshold := hl.1
  cover := by
    have hs := h.size
    unfold need at hs
    change (Λ.forest.A.card:ℝ) + 2*ε*scale m ≤ (∑ e, B.wt e*((B.X e).A.card:ℝ)) +
      (((m+1)/d:ℕ):ℝ)
    linarith only [hs,(B.totals h.unit h.nn).1]

structure Goals (B : Family W I a L) (p : Law Hue) (q δ u ε : ℝ) (j : ℕ) : Prop where
  room : 128*n+100 ≤ m+1
  start : 2000 ≤ 4+28*n
  depth : 4+28*n ≤ j
  prefix_size : (W.initial.X.pos.card:ℝ) ≤ tol q*j/20
  count : |(r:ℝ)-((m+1:ℕ):ℝ)*p.mass 0| ≤ tol q*j/100
  count_pos : 2*(r:ℝ) ≤ ((m+1:ℕ):ℝ)*p.mass 1 + tol q*j/100
  high : 4*u ≤ tol q*j/2
  pairs : 8*u + δ ≤ (p.mass 1)^2*(((4+28*n)/840:ℕ):ℝ)
  parent : (r:ℝ)-b-tol q*j/100 + need m L a ε ≤ B.parents
  vertices : (Λ.cut.C.card:ℝ)-tol q*m/400 + need m L a ε ≤ B.vertices
  edges : ((internal G Λ.cut.C).card:ℝ)-tol q*m/400 + need m L a ε ≤ B.edges
  largest : let D := aboveRange m j \ W.initial.X.dif
            (D.card:ℝ)-u + need m L a ε ≤ ∑ v ∈ D, B.atDiff v
  windows : ∀ l, j ≤ l → l ≤ m → (1-p.mass 1)*(window m j l).card-tol q*l/16 +
    need m L a ε ≤ ∑ v ∈ window m j l, B.atDiff v

theorem Bounds.convert (h : B.Bounds p q A ε j d) (hl : Large m L c q A ε)
    (g : B.Goals p q δ u ε j) (hc : m ≤ c*j) :
    Split.Bounds W (h.plan hl) δ u := by
  refine ⟨g.room,g.start,g.depth,g.prefix_size,fun e => B.sub e.val.1,B.fresh,B.length_lt,
    ?_,g.count,g.count_pos,g.high,g.pairs,?_,?_,?_,?_,?_⟩
  · intro e v hv
    change B.ask e (.inr (false,e.val.2 v)) = 0 ↔ _
    rw [B.typeAt e v hv]
    simp [ink]
  · refine ⟨.inl 1,rfl,?_⟩
    exact add_budget g.parent (B.totals h.unit h.nn).2.1
  · refine ⟨.inl 0,rfl,?_⟩
    exact add_budget g.vertices (B.totals h.unit h.nn).1
  · refine ⟨.inl 2,rfl,?_⟩
    exact add_budget g.edges (B.totals h.unit h.nn).2.2
  · refine ⟨.inl 3,rfl,?_⟩
    exact add_budget g.largest (B.boundaries h.unit h.nn _)
  intro l hj hm
  obtain ⟨i,hi,hu⟩ := depth_exists (lt_of_lt_of_le (by omega : 0 < 4+28*n) g.depth) hc hj hm
  let v := Box.depth m j i.val
  have hv : v ≤ m := min_le_left _ _
  refine ⟨v,hi,hv,.inr i,rfl,?_⟩
  have ht := g.windows v (hj.trans hi) hv
  have ha : tol q*(v:ℝ) ≤ tol q*(2*l) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (tol_pos h.rate).le
  apply add_budget _ (B.boundaries h.unit h.nn (window m j v))
  linarith only [ht,ha]
where
  add_budget {x y z : ℝ} (h₁ : x + need m L a ε ≤ y)
      (h₂ : y ≤ z + loss m L a) : x + 2*ε*scale m ≤ z := by
    unfold need at h₁;linarith only [h₁,h₂]

end Family

end RandomTree.Supply.Box
