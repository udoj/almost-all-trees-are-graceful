import Graceful.SplitModel

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

open Prune Rounding Restricted
namespace Split
variable {k s b t d n j : ℕ} {G : SimpleGraph (Fin (m+1))} {z : Fin (m+1)}
    {Λ : Layout G z k r s b K t} {W : FixedPart Λ n}
    {E J : Type} [Fintype E] [Fintype J] {C : Catalogue Λ E}
    {w : E → ℝ} {N B δ u : ℝ}

structure Bounds (W : FixedPart Λ n) (P : Plan C p q d j J) (δ u : ℝ) : Prop where
  room : 128*n+100 ≤ m+1
  start : 2000 ≤ 4+28*n
  depth : 4+28*n ≤ j
  prefix_size : (W.initial.X.pos.card:ℝ) ≤ tol q*j/20
  available : ∀ e, (C.X e).A ⊆ W.available
  positions : ∀ e, Disjoint W.initial.X.pos (C.X e).pos
  lengths : ∀ e, ∀ a ∈ (C.X e).dif, a < m+1-(4+28*n)
  typeAt : ∀ e, ∀ v ∈ (C.X e).A, C.want e (.inr (false,(C.X e).f v)) = 0 ↔
    v ∈ Λ.sites.parents
  count : |(r:ℝ)-((m+1:ℕ):ℝ)*p.mass 0| ≤ tol q*j/100
  count_pos : 2*(r:ℝ) ≤ ((m+1:ℕ):ℝ)*p.mass 1 + tol q*j/100
  high : 4*u ≤ tol q*j/2
  pairs : 8*u + δ ≤ (p.mass 1)^2*(((4+28*n)/840:ℕ):ℝ)
  parent : P.lower (fun e => (((C.X e).A ∩ Λ.sites.parents).card:ℝ))
    ((r:ℝ)-b-tol q*j/100)
  vertices : P.lower (fun e => ((C.X e).A.card:ℝ)) (Λ.cut.C.card-tol q*m/400)
  edges : P.lower (fun e => ((C.X e).dif.card:ℝ)) ((internal G Λ.cut.C).card-tol q*m/400)
  largest : P.lower (hitsIn C (aboveRange m j \ W.initial.X.dif))
    ((aboveRange m j \ W.initial.X.dif).card-u)
  windows : ∀ l, j ≤ l → l ≤ m → ∃ l', l ≤ l' ∧ l' ≤ m ∧
    P.lower (hitsIn C (window m j l')) ((1-p.mass 1)*(window m j l').card-tol q*l/8)

theorem Bounds.weighted {P : Plan C p q d j J} (h : Bounds W P δ u)
    (hm : 20 ≤ m) (hj : 20*j ≤ m) : Weighted W (P.first hm hj) q δ u j := by
  refine ⟨h.room,h.start,h.depth,h.prefix_size,fun e => h.available e.1,
    fun e => h.positions e.1,fun e => h.lengths e.1,fun e => h.typeAt e.1,
    fun e a _ => copies_avoid C hm hj e a,h.count,h.count_pos,h.high,h.pairs,
    P.lift_lower hm hj h.parent,P.lift_lower hm hj h.vertices,P.lift_lower hm hj h.edges,
    P.lift_lower hm hj h.largest,?_⟩
  intro l hl hl'
  obtain ⟨l',h1,h2,h3⟩ := h.windows l hl hl'
  exact ⟨l',h1,h2,P.lift_lower hm hj h3⟩

end Split

end RandomTree.Supply
