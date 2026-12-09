import Graceful.CountLimit

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

open Prune Rounding Restricted
variable {k s b t d n j : ℕ} {G : SimpleGraph (Fin (m+1))} {z : Fin (m+1)}
    {Λ : Layout G z k r s b K t} {W : FixedPart Λ n} {x : Index m → Hue} {δ u : ℝ}
    {E J : Type} [Fintype E] [Fintype J] {C : Catalogue Λ E} {F : First C p d J}
    {B : Finset E} {M : Matched Λ d x}

def Lower (F : First C p d J) (g : E → ℝ) (a : ℝ) :=
  ∃ i, F.test i = g ∧ a + 2*F.error*F.scale ≤ ∑ e, F.w e*g e

theorem Lower.bound {g : E → ℝ} {a : ℝ} (h : Lower F g a)
    (ho : F.objectives B) : a ≤ ∑ e ∈ B, g e := by
  obtain ⟨i,rfl,hi⟩ := h
  linarith only [hi,(abs_le.mp (ho i)).1]

def hitsIn (C : Catalogue Λ E) (S : Finset ℕ) (e : E) : ℝ :=
  ((S ∩ (C.X e).dif).card:ℝ)

/-- Deterministic requirements on the catalogue and its fractional weights.
Different depths may use the same objective. -/
structure Weighted (W : FixedPart Λ n) (F : First C p d J) (q δ u : ℝ) (j : ℕ) : Prop where
  room : 128*n+100 ≤ m+1
  start : 2000 ≤ 4+28*n
  depth : 4+28*n ≤ j
  prefix_size : (W.initial.X.pos.card:ℝ) ≤ tol q*j/20
  available : ∀ e, (C.X e).A ⊆ W.available
  positions : ∀ e, Disjoint W.initial.X.pos (C.X e).pos
  lengths : ∀ e, ∀ a ∈ (C.X e).dif, a < m+1-(4+28*n)
  typeAt : ∀ e, ∀ v ∈ (C.X e).A, C.want e (.inr (false,(C.X e).f v)) = 0 ↔
    v ∈ Λ.sites.parents
  avoid : ∀ e, ∀ a ∈ (C.X e).dif, a ≤ m-j → C.want e (.inr (true,lab m a)) ≠ 1
  count : |(r:ℝ)-((m+1:ℕ):ℝ)*p.mass 0| ≤ tol q*j/100
  count_pos : 2*(r:ℝ) ≤ ((m+1:ℕ):ℝ)*p.mass 1 + tol q*j/100
  high : 4*u ≤ tol q*j/2
  pairs : 8*u + δ ≤ (p.mass 1)^2*(((4+28*n)/840:ℕ):ℝ)
  parent : Lower F (fun e => (((C.X e).A ∩ Λ.sites.parents).card:ℝ))
    ((r:ℝ)-b-tol q*j/100)
  vertices : Lower F (fun e => ((C.X e).A.card:ℝ)) (Λ.cut.C.card-tol q*m/400)
  edges : Lower F (fun e => ((C.X e).dif.card:ℝ)) ((internal G Λ.cut.C).card-tol q*m/400)
  largest : Lower F (hitsIn C (aboveRange m j \ W.initial.X.dif))
    ((aboveRange m j \ W.initial.X.dif).card-u)
  windows : ∀ l, j ≤ l → l ≤ m → ∃ l', l ≤ l' ∧ l' ≤ m ∧
    Lower F (hitsIn C (window m j l')) ((1-p.mass 1)*(window m j l').card-tol q*l/8)

structure Chosen (W : FixedPart Λ n) (F : First C p d J)
    (B : Finset E) (M : Matched Λ d x) : Prop where
  matching : Matching C.use B
  accepts : ∀ e ∈ B, Accepts C.use C.want (paint x) e
  obj : F.objectives B
  glued : Piece.Glued W.initial.X C.X B ⟨M.A,M.f,M.valid⟩

theorem Weighted.choose (h : Weighted W F q δ u j) (hx : F.good x) :
    ∃ B M, Chosen (x:=x) W F B M := by
  obtain ⟨B,hm,hy,ho⟩ := hx
  let I := W.attach C h.available h.positions h.lengths
  let S := I.seed B x
  have hc := F.covers ho
  obtain ⟨Y,hY⟩ := Piece.glue S.away (fun e he f hf hn => C.apart (hm e he f hf hn))
  have hs : S.part.A ⊆ Y.A := by rw [hY.vertices];exact subset_union_left
  have hi : Y.A ⊆ Λ.cut.C := by
    rw [hY.vertices];exact union_subset S.inside (biUnion_subset.mpr fun e _ => C.inside e)
  have hr : Y.A ⊆ Λ.region := by
    rw [hY.vertices];exact union_subset S.region (biUnion_subset.mpr fun e _ => C.region e)
  have hp : Disjoint Y.pos (openPos x) := by
    rw [hY.positions]
    exact Piece.union_disjoint S.positions (fun e he => (C.spare (hy e he)).1)
  have hd : Disjoint Y.dif (openDiff x) := by
    rw [hY.differences]
    exact Piece.union_disjoint S.differences (fun e he => (C.spare (hy e he)).2)
  have hl : Λ.forest.A.card-Y.A.card ≤ (m+1)/d := by rw [hY.count,Nat.sub_le_iff_le_add];omega
  exact ⟨B,⟨Y.A,Y.f,Y.valid,hi,S.start.trans hs,fun _ hv => (hY.left (S.start hv)).trans
    (S.agrees hv),hr,hl,hp.symm,hd.symm⟩,hm,hy,ho,hY⟩

end RandomTree.Supply
