import Graceful.Gluing
import Graceful.Reweight

/-! A placement requests a token, the positions it occupies and its
internal differences. Alternative placements can share a token. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function Placement Colour Rounding Restricted
open scoped Classical
variable {N K k r s b t d : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N}
    {y : Draw N → Hue} {L : Layout G z k r s b K t} {E : Type}

abbrev Resource (N : ℕ) := Fin N ⊕ Draw N

def fixed : Law Hue where
  mass a := if a = 0 then 1 else 0
  pos a := by split <;> norm_num
  total := by simp

def palette (p : Law Hue) : Resource N → Law Hue := Sum.elim (fun _ => fixed) (fun _ => p)
def paint (y : Draw N → Hue) : Resource N → Hue := Sum.elim (fun _ => 0) y

def Layout.region (L : Layout G z k r s b K t) :=
  L.first.A ∪ L.forest.A ∪ zone G 2 (L.sites.parents ∪ L.sites.stars)

structure Catalogue (L : Layout G z k r s b K t) (E : Type) where
  X : E → Piece G
  use : E → Finset (Resource N)
  want : E → Resource N → Hue
  token : E → Fin N
  ticket : ∀ e, Sum.inl (token e) ∈ use e
  inside : ∀ e, (X e).A ⊆ L.cut.C
  region : ∀ e, (X e).A ⊆ L.region
  separated : ∀ e j, token e ≠ token j → ∀ v ∈ (X e).A, ∀ u ∈ (X j).A, v ≠ u ∧ ¬ G.Adj v u
  positions : ∀ e, ∀ x ∈ (X e).pos, Sum.inr (false,x) ∈ use e ∧ want e (.inr (false,x)) ≠ 1
  lengths : ∀ e, ∀ m ∈ (X e).dif, ∃ i : Fin N, i.val = m ∧ Sum.inr (true,i) ∈ use e ∧
    (4*m ≤ 3*N → want e (.inr (true,i)) ≠ 1)

namespace Catalogue
variable (C : Catalogue L E) {e j : E}

theorem apart (h : Disjoint (C.use e) (C.use j)) : (C.X e).Apart (C.X j) := by
  have hn : C.token e ≠ C.token j :=
    fun he => disjoint_left.mp h (C.ticket e) (by rw [he];exact C.ticket j)
  have hh := C.separated e j hn
  refine ⟨disjoint_left.mpr (fun v hv hu => (hh v hv v hu).1 rfl),
    fun v hv u hu => (hh v hv u hu).2,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  · intro x hx hy
    exact disjoint_left.mp h (C.positions e x hx).1 (C.positions j x hy).1
  intro m hm hm'
  obtain ⟨i,hi,hu,_⟩ := C.lengths e m hm
  obtain ⟨i',hi',hu',_⟩ := C.lengths j m hm'
  have he : i = i' := Fin.ext (hi.trans hi'.symm)
  exact disjoint_left.mp h hu (by rw [he];exact hu')

theorem spare (he : Accepts C.use C.want (paint y) e) :
    Disjoint (C.X e).pos (openPos y) ∧ Disjoint (C.X e).dif (openDiff y) := by
  constructor
  · refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨h₁,h₂⟩ := C.positions e x hx
    exact h₂ ((he _ h₁).symm.trans (mem_filter.mp hy).2)
  refine disjoint_left.mpr ?_
  intro m hm hy
  obtain ⟨i,hi,hu,hc⟩ := C.lengths e m hm
  obtain ⟨j,hj,hj'⟩ := mem_image.mp hy
  have heq : i = j := Fin.ext (hi.trans hj'.symm)
  subst j m
  obtain ⟨_,_,h₁,h₂⟩ := mem_filter.mp hj
  exact hc h₁ ((he _ hu).symm.trans h₂)

end Catalogue

structure Seed (C : Catalogue L E) (M : Finset E) (y : Draw N → Hue) where
  part : Piece G
  inside : part.A ⊆ L.cut.C
  region : part.A ⊆ L.region
  start : L.first.A ⊆ part.A
  agrees : Set.EqOn part.f L.first.f ↑L.first.A
  away : ∀ e ∈ M, part.Apart (C.X e)
  positions : Disjoint part.pos (openPos y)
  differences : Disjoint part.dif (openDiff y)

end RandomTree.Prune
