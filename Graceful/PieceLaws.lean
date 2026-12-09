import Graceful.PieceLayout

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
variable {G : SimpleGraph (V m)} {z : V m} {Λ : Layout G z k r s b K t}
    {W : FixedPart Λ n}
variable {D T M : ℕ} {ε : ℝ}
namespace Pieces
variable (U : Pieces W)

abbrev Tok := U.Ordinary ⊕ Aux W

def token : U.Tok → V m := Sum.elim Subtype.val Subtype.val
def vertices : U.Tok → Finset (V m) := Sum.elim U.forest.block U.star

theorem card (u : U.Tok) : (U.vertices u).card ≤ t+9 := by
  cases u with
  | inl i => exact (U.forest.size _ i.property).trans (by omega)
  | inr i => change (U.star i).card ≤ _;rw [U.star_size];omega

theorem avail (u : U.Tok) : U.vertices u ⊆ W.available := by
  intro v hv
  cases u with
  | inl i => exact mem_union_left _ (U.forest.sub _ i.property hv)
  | inr i => exact mem_union_right _ (in_zone.mpr ⟨i.val,i.property,U.near i hv⟩)

theorem core (u : U.Tok) : U.vertices u ⊆ Λ.cut.C := by
  intro v hv
  cases u with
  | inl i => exact Λ.forest.inside (U.forest.sub _ i.property hv)
  | inr i => exact Λ.cut.star_ball (aux_site i) ((U.near i hv).mono (by decide))

theorem apart (u v : U.Tok) (hne : U.token u ≠ U.token v) :
    ∀ x ∈ U.vertices u, ∀ y ∈ U.vertices v, x ≠ y ∧ ¬G.Adj x y := by
  rcases u with i|i <;> rcases v with l|l
  · exact U.forest.sep _ i.property _ l.property hne
  · exact U.sep_cross i l
  · intro x hx y hy
    obtain ⟨h₁,h₂⟩ := U.sep_cross l i _ hy _ hx
    exact ⟨Ne.symm h₁,fun he => h₂ he.symm⟩
  exact U.sep_aux i l hne

theorem token_inj : Injective U.token := by
  rintro (i|i) (l|l) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact ((U.sep_cross i l _ (U.forest.self _ i.property) _ (mem_insert_self _ _)).1 h).elim
  · exact ((U.sep_cross l i _ (U.forest.self _ l.property) _ (mem_insert_self _ _)).1 h.symm).elim
  exact congrArg Sum.inr (Subtype.ext h)

abbrev Cell (D j T : ℕ) := (U.Ordinary × ↥(plain m D T)) ⊕
  (Aux W × StarIx D (4+28*n) j T)

def owner : U.Cell D j T → U.Tok := Sum.map Prod.fst Prod.fst

def sun (D i : ℕ) (hD : Width D) (side : Bool) (u : Aux W) (v : V m) : Law (V m) :=
  if v = u.val then centerLaw m D (4+28*n) i hD U.phase side else leafLaw m D i hD side

def P (hD : Width D) : U.Cell D j T → V m → Law (V m)
  | .inl e => fun v => forestLaw m D e.2.val hD.pos (U.col v)
  | .inr e => U.sun D e.2.2.val hD e.2.1 e.1

theorem atoms (g : Geometry m D (4+28*n) j T) (u : U.Cell D j T) :
    Spread (U.P g.width u) (3/(D:ℝ)) := by
  refine ⟨by positivity,?_⟩
  intro v x
  have hh : (1:ℝ)/D ≤ 3/D := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rcases u with e|e
  · exact (forest_atom g.width.pos e.2.property _ _).trans hh
  simp only [P,sun]
  split
  · exact (center_atom g.width e.2.2.property g.size U.phase e.2.1 x).trans
      (div_le_div_of_nonneg_right (by split <;> norm_num) (by positivity))
  exact (leaf_atom g.width e.2.2.property g.size _ _).trans hh

theorem avoid (g : Geometry m D (4+28*n) j T) (u : U.Cell D j T) (v)
    (_hv : v ∈ U.vertices (U.owner u)) (x) (hx : (U.P g.width u v).mass x ≠ 0) :
    x ∉ W.initial.X.pos := by
  rcases u with e|e
  · exact g.safe (hd:=g.width.pos) U.free e.2.property hx
  simp only [P,sun] at hx
  split at hx
  · exact g.safe_center U.free e.2.2.property hx
  exact g.safe_leaf U.free e.2.2.property hx

theorem legal (g : Geometry m D (4+28*n) j T) (u : U.Cell D j T)
    (v) (hv : v ∈ U.vertices (U.owner u)) (w) (hw : w ∈ U.vertices (U.owner u))
    (ha : G.Adj v w) (x) (hx : (U.P g.width u v).mass x ≠ 0)
    (y) (hy : (U.P g.width u w).mass y ≠ 0) :
    distLabel x y < m+1-(4+28*n) := by
  have he : distLabel x y = distLabel y x := by unfold distLabel;omega
  rcases u with e|e
  · have h₁ := g.sep
    have h₂ := g.cut
    have h₃ := U.alt v w ha
    simp only [P] at hx hy
    cases hc : U.col v <;> simp [hc] at h₃ <;> rw [hc] at hx <;> rw [h₃] at hy
    · have := forest_dist g.width.pos e.2.property hx hy;omega
    have := forest_dist g.width.pos e.2.property hy hx;omega
  have hh := (grid_mem g.width).mp e.2.2.property
  simp only [P,sun] at hx hy
  rcases U.inner e.1 hv hw ha with ⟨h,h'⟩|⟨h,h'⟩
  · rw [if_pos h] at hx
    rw [if_neg (show w ≠ e.1.val from fun hw => ha.ne (h.trans hw.symm))] at hy
    have := star_dist e.2.2.property g.size hx hy;omega
  rw [if_pos h] at hy
  rw [if_neg (show v ≠ e.1.val from fun hv => ha.ne (hv.trans h.symm))] at hx
  have := star_dist e.2.2.property g.size hy hx;omega

end Pieces

end RandomTree.Supply.Box
