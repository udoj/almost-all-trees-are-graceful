import Graceful.ChosenPieces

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

variable (g : Chosen W F B M) (h : Weighted W F q δ u j)
include g h

theorem Chosen.parent_rule (v) (hv : v ∈ M.A) (hx : M.f v ∈ originalA x) :
    v ∈ Λ.sites.parents ∨ M.f v ∈ W.initial.X.pos := by
  rw [g.vertices_eq] at hv
  rcases mem_union.mp hv with hi|hi
  · exact .inr (mem_image.mpr ⟨v,hi,(g.glued.left hi).symm⟩)
  obtain ⟨e,he,ha⟩ := mem_biUnion.mp hi
  exact .inl ((h.typeAt e v ha).mp ((g.position_colour he ha).symm.trans (mem_filter.mp hx).2))

theorem Chosen.protected_lengths (hj : j ≤ m) : originalD j x ⊆ leftOver M := by
  intro a ha
  obtain ⟨ha',ht⟩ := mem_filter.mp ha
  obtain ⟨hlo,hup⟩ := mem_Icc.mp ha'
  refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hlo,by omega⟩,?_⟩
  rw [g.differences_eq]
  intro hu
  rcases mem_union.mp hu with hv|hv
  · rw [W.initial.interval] at hv
    have := (mem_Icc.mp hv).1
    have := h.depth
    omega
  obtain ⟨e,he,hv'⟩ := mem_biUnion.mp hv
  obtain ⟨i,hi,hi',_⟩ := C.lengths e a hv'
  have hi'' : lab m a = i := hi ▸ lab_same i
  apply h.avoid e a hv' hup
  rw [hi''] at ht ⊢
  exact (g.accepts e he _ hi').symm.trans ht

theorem Chosen.free_count (hy : Typical p q j x) :
    ((originalA x \ M.A.image M.f).card:ℝ) ≤ b + tol q*j/20 := by
  have hv := (h.parent.bound g.obj).trans (g.parent_hits h)
  have hc := congrArg (fun n : ℕ => (n:ℝ)) (card_sdiff_add_card_inter (originalA x) (M.A.image M.f))
  push_cast at hc
  linarith only [hv,hc,abs_le.mp hy.1,abs_le.mp h.count]

theorem Chosen.vertex_count : ((Λ.cut.C \ M.A).card:ℝ) ≤ tol q*m/400 := by
  have hc : M.A.card = W.initial.X.A.card + ∑ e ∈ B, (C.X e).A.card := g.glued.count
  have ht := congrArg (fun n : ℕ => (n:ℝ)) (card_sdiff_add_card_eq_card M.inside)
  rw [hc] at ht
  push_cast at ht
  linarith only [ht,h.vertices.bound g.obj,Nat.cast_nonneg (α:=ℝ) W.initial.X.A.card]

theorem Chosen.edge_count :
    ((internal G Λ.cut.C \ internal G M.A).card:ℝ) ≤ tol q*m/400 := by
  have hh : B.biUnion (fun e => (C.X e).dif) ⊆ lengths G M.A M.f := by
    rw [g.differences_eq];exact subset_union_right
  have hi := card_le_card hh
  rw [card_biUnion g.disjoint_lengths,lengths,card_image_of_injOn M.valid.diff] at hi
  have hu := Nat.cast_le (α:=ℝ) |>.mpr hi
  rw [Nat.cast_sum] at hu
  have ht := congrArg (fun n : ℕ => (n:ℝ))
    (card_sdiff_add_card_eq_card (internal_mono G M.inside))
  push_cast at ht
  linarith only [ht,hu,h.edges.bound g.obj]

theorem Chosen.high_count : ((over (m:=m) j (leftOver M)).card:ℝ) ≤ u := by
  let S := aboveRange m j \ W.initial.X.dif
  have hs : (leftOver M).filter (fun d => m-j < d) ⊆ S \ lengths G M.A M.f := by
    intro a ha
    obtain ⟨ha',he⟩ := mem_filter.mp ha
    obtain ⟨hi,hn⟩ := mem_sdiff.mp ha'
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi,he⟩,fun hz =>
      hn (g.differences_eq ▸ mem_union_left _ hz)⟩,hn⟩
  have hc := congrArg (fun n : ℕ => (n:ℝ)) (card_sdiff_add_card_inter S (lengths G M.A M.f))
  push_cast at hc
  have hv := (h.largest.bound g.obj).trans (g.window_le S)
  have hh : (S.card:ℝ)-u ≤ ((S ∩ lengths G M.A M.f).card:ℝ) := hv
  refine (Nat.cast_le.mpr (card_image_le.trans (card_le_card hs))).trans ?_
  linarith only [hh,hc]

end RandomTree.Supply
