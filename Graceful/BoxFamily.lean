import Graceful.BoxConflicts

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
variable {G : SimpleGraph (V m)} {z : V m} {Λ : Layout G z k r s b K t}
    {W : FixedPart Λ n} {I : Type} {a : ℝ} {L : ℕ}

structure Family (W : FixedPart Λ n) (I : Type) (a : ℝ) (L : ℕ) where
  part : I → Finset (V m)
  token : I → V m
  P : I → V m → Law (V m)
  weight : I → ℝ
  pos : ∀ i, 0 ≤ weight i
  spread : ∀ i, Spread (P i) a
  size : ∀ i, (slotsOf G (part i)).card ≤ L
  sub : ∀ i, part i ⊆ W.available
  inside : ∀ i, part i ⊆ Λ.cut.C
  apart : ∀ i l, token i ≠ token l → ∀ v ∈ part i, ∀ w ∈ part l, v ≠ w ∧ ¬G.Adj v w
  avoid : ∀ i v, v ∈ part i → ∀ x, (P i v).mass x ≠ 0 → x ∉ W.initial.X.pos
  short : ∀ i v, v ∈ part i → ∀ w, w ∈ part i → G.Adj v w →
    ∀ x, (P i v).mass x ≠ 0 → ∀ y, (P i w).mass y ≠ 0 → distLabel x y < m+1-(4+28*n)

theorem avail_region : W.available ⊆ Λ.region := by
  intro v hv
  rcases mem_union.mp hv with h|h
  · exact mem_union_left _ (mem_union_right _ h)
  obtain ⟨i,hi,hh⟩ := in_zone.mp h
  exact mem_union_right _ (in_zone.mpr ⟨i,mem_union_right _ (mem_sdiff.mp hi).1,hh.incr⟩)

def ink (A : Finset (V m)) (v : V m) : Hue := if v ∈ A then 0 else 2

namespace Family
variable (B : Family W I a L)

def good (e : I × Map m) :=
  (product (B.P e.1)).mass e.2 ≠ 0 ∧ Prune.Valid G (B.part e.1) e.2

abbrev Row := {e : I × Map m // B.good e}

def X (e : B.Row) : Piece G := ⟨B.part e.val.1,e.val.2,e.property.2⟩

def ask (e : B.Row) : Resource (m+1) → Hue
  | .inr (false,x) => if x ∈ ((B.part e.val.1 ∩ Λ.sites.parents).image e.val.2) then 0 else 2
  | _ => 0

def use (e : B.Row) : Finset (Resource (m+1)) :=
  insert (.inl (B.token e.val.1)) (((slotsOf G (B.part e.val.1)).image
    (key e.val.2)).image Sum.inr)

theorem uses (e : B.Row) (x : Index m) :
    Sum.inr x ∈ B.use e ↔ occurs G (B.part e.val.1) x e.val.2 := by
  simp [use,occurs]

theorem ticket (e : B.Row) (x : V m) : Sum.inl x ∈ B.use e ↔ B.token e.val.1 = x := by
  simp [use,eq_comm]

theorem typeAt (e : B.Row) (v : V m) (hv : v ∈ (B.X e).A) :
    B.ask e (.inr (false,e.val.2 v)) = ink Λ.sites.parents v := by
  unfold ask ink
  have hh : e.val.2 v ∈ ((B.part e.val.1 ∩ Λ.sites.parents).image e.val.2) ↔
      v ∈ Λ.sites.parents := by
    constructor
    · intro h
      obtain ⟨u,hu,he⟩ := mem_image.mp h
      rw [← e.property.2.inj (mem_inter.mp hu).1 hv he]
      exact (mem_inter.mp hu).2
    exact fun h => mem_image_of_mem _ (mem_inter.mpr ⟨hv,h⟩)
  simp only [hh]

theorem assigned (e : B.Row) (v : V m) : (B.P e.val.1 v).mass (e.val.2 v) ≠ 0 := by
  intro h
  exact e.property.1 (prod_eq_zero (mem_univ v) h)

theorem fresh (e : B.Row) : Disjoint W.initial.X.pos (B.X e).pos := by
  apply disjoint_right.mpr
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  exact B.avoid _ _ hv _ (B.assigned e v)

theorem length_lt (e : B.Row) (d) (hd : d ∈ (B.X e).dif) : d < m+1-(4+28*n) := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
  induction u using Sym2.inductionOn with
  | _ v w =>
    obtain ⟨hv,hw,hg⟩ := edge_ends (G:=G) (S:=(B.X e).A) (inr_mem_disjSum.mpr hu)
    exact B.short _ _ hv _ hw hg _ (B.assigned e v) _ (B.assigned e w)

def cat : Catalogue Λ B.Row where
  X := B.X
  use := B.use
  want := B.ask
  token e := B.token e.val.1
  ticket e := (B.ticket e _).mpr rfl
  inside e := B.inside _
  region e := (B.sub _).trans avail_region
  separated e l := B.apart _ _
  positions e x hx := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    refine ⟨(B.uses e _).mpr ⟨.inl v,inl_mem_disjSum.mpr hv,rfl⟩,?_⟩
    change B.ask e (.inr (false,e.val.2 v)) ≠ 1
    rw [B.typeAt e v hv]
    unfold ink;split <;> decide
  lengths e d hd := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    exact ⟨lab m _,lab_val (Box.short _ u),(B.uses e _).mpr ⟨.inr u,inr_mem_disjSum.mpr hu,rfl⟩,
      fun _ => by change (0:Hue) ≠ 1;decide⟩

theorem rank (e : B.Row) : (B.cat.use e).card ≤ L+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (card_image_le.trans (B.size _))) _)

end Family

end RandomTree.Supply.Box
