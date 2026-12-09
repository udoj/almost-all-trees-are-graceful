import Graceful.ShapePruneDefs
import Graceful.GrowthRate
import Graceful.EdgeBijection

/-! Trees chosen uniformly up to isomorphism. The numerator counts
unrooted classes, even when several root orbits witness failure. -/
noncomputable section
namespace RandomTree.Shapes
open Finset Filter SimpleGraph
open scoped Classical Topology

def byIso (n : ℕ) : Setoid (SimpleGraph (Fin n)) where
  r G H := Nonempty (G ≃g H)
  iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩,fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨RelIso.trans e f⟩⟩

abbrev Shape (n : ℕ) := Quotient (byIso n)
def shape {n : ℕ} (G : SimpleGraph (Fin n)) : Shape n := Quotient.mk (byIso n) G

theorem shape_eq {n : ℕ} {G H : SimpleGraph (Fin n)} :
    shape G = shape H ↔ Nonempty (G ≃g H) := ⟨Quotient.exact,fun h => Quotient.sound (s:=byIso n) (a:=G) (b:=H) h⟩

def allShapes (n : ℕ) : Finset (Shape n) := (allTrees n).image shape

def badShapes (n : ℕ) : Finset (Shape n) :=
  ((allTrees n).filter fun G => ¬AllZeros G).image shape

variable {T : Type} (S : Species T)
    (model₁ : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), G.IsTree → ∀ z, ∃ x ∈ S.level n, S.Represents G z x)
    (model₂ : ∀ {n : ℕ} (x : T), x ∈ S.level n → ∃ (G : SimpleGraph (Fin n)) (z : Fin n),
      G.IsTree ∧ S.Represents G z x)
    (model₃ : ∀ {n : ℕ} {G H : SimpleGraph (Fin n)} {z u : Fin n} {x y : T},
      G.IsTree → H.IsTree → S.Represents G z x → S.Represents H u y →
      (x = y ↔ ∃ e : G ≃g H, e z = u))

include model₁ model₃ in
theorem exceptions_le (n : ℕ) : (badShapes n).card ≤ ((S.level n).filter S.Bad).card := by
  haveI : Nonempty T := ⟨S.root 0⟩
  have witness (q : Shape n) (hq : q ∈ badShapes n) :
      ∃ x ∈ (S.level n).filter S.Bad, ∃ (G : SimpleGraph (Fin n)) (u : Fin n),
        G.IsTree ∧ S.Represents G u x ∧ shape G = q := by
    obtain ⟨G,hG,rfl⟩ := mem_image.mp hq
    obtain ⟨ht,hn⟩ := mem_filter.mp hG
    have hg : G.IsTree := (mem_filter.mp ht).2
    rw [covers_iff] at hn
    obtain ⟨u,hu⟩ := not_forall.mp hn
    obtain ⟨x,hx,hr⟩ := model₁ G hg u
    exact ⟨x,mem_filter.mpr ⟨hx,⟨n,G,u,hg,hr,hu⟩⟩,G,u,hg,hr,rfl⟩
  choose! f h₁ h₂ using witness
  apply card_le_card_of_injOn f h₁
  intro a ha b hb he
  obtain ⟨G,u,hG,hu,rfl⟩ := h₂ a ha
  obtain ⟨H,v,hH,hv,rfl⟩ := h₂ b hb
  obtain ⟨e,_⟩ := (model₃ hG hH hu hv).mp he
  exact shape_eq.mpr ⟨e⟩

include model₁ model₂ model₃ in
theorem rooted_le (n : ℕ) : (S.level n).card ≤ n*(allShapes n).card := by
  haveI : Nonempty T := ⟨S.root 0⟩
  have pick (q : Shape n) (hq : q ∈ allShapes n) :
      ∃ G : SimpleGraph (Fin n), G.IsTree ∧ shape G = q := by
    obtain ⟨G,hG,rfl⟩ := mem_image.mp hq
    exact ⟨G,(mem_filter.mp hG).2,rfl⟩
  choose! g hg hq using pick
  have rep (p : Fin n × Shape n) (h : p ∈ univ ×ˢ allShapes n) :
      ∃ x ∈ S.level n, S.Represents (g p.2) p.1 x :=
    model₁ _ (hg p.2 (mem_product.mp h).2) _
  choose! f _ hf using rep
  rw [show n*(allShapes n).card = ((univ : Finset (Fin n)) ×ˢ allShapes n).card from by simp]
  apply card_le_card_of_surjOn f
  intro x hx
  obtain ⟨G,u,hG,hu⟩ := model₂ _ hx
  have hv : shape G ∈ allShapes n :=
    mem_image.mpr ⟨G,mem_filter.mpr ⟨mem_univ _,hG⟩,rfl⟩
  obtain ⟨e⟩ := shape_eq.mp (hq (shape G) hv)
  obtain ⟨v,he⟩ := e.surjective u
  have hp : (v,shape G) ∈ univ ×ˢ allShapes n := mem_product.mpr ⟨mem_univ _,hv⟩
  exact ⟨(v,shape G),hp,(model₃ (hg _ hv) hG (hf _ hp) hu).mpr ⟨e,he⟩⟩

end RandomTree.Shapes
