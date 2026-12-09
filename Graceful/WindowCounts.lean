import Graceful.MatchingCounts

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

theorem Chosen.end_count (hq : 0 < q) (hy : Typical p q j x) (l : ℕ) (hl : j ≤ l)
    (hm : l ≤ m) :
    ((top m l ((leftOver M ∩ Icc 1 (m-j)) \ originalD j x)).card:ℝ) ≤ tol q*l/4 := by
  obtain ⟨l',hl',hm',hw⟩ := h.windows l hl hm
  let S := window m j l'
  let D := lengths G M.A M.f
  let P := S ∩ originalD j x
  have hsub : P ⊆ S \ D := by
    intro a ha
    obtain ⟨hi,hd⟩ := mem_inter.mp ha
    exact mem_sdiff.mpr ⟨hi,(mem_sdiff.mp (g.protected_lengths h (hl.trans hm) hd)).2⟩
  have hu : top m l ((leftOver M ∩ Icc 1 (m-j)) \ originalD j x) ⊆ (S \ D) \ P := by
    intro a ha
    obtain ⟨ha',hc⟩ := mem_filter.mp ha
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha'
    obtain ⟨h₃,h₄⟩ := mem_inter.mp h₁
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨h₄,hc.trans hl'⟩,
      (mem_sdiff.mp h₃).2⟩,fun h' => h₂ (mem_inter.mp h').2⟩
  have hc := congrArg (fun n : ℕ => (n:ℝ)) (card_sdiff_add_card_eq_card hsub)
  have hr := congrArg (fun n : ℕ => (n:ℝ)) (card_sdiff_add_card_inter S D)
  push_cast at hc hr
  have hd : (1-p.mass 1)*S.card-tol q*l/8 ≤ ((S ∩ D).card:ℝ) :=
    (hw.bound g.obj).trans (g.window_le _)
  have hh : -(tol q*j/100) ≤ (P.card:ℝ) - (S.card:ℝ)*p.mass 1 :=
    (abs_le.mp (hy.2.2 l' hm')).1
  refine (Nat.cast_le.mpr (card_le_card hu)).trans ?_
  linarith only [hc,hr,hd,hh,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (tol_pos hq).le,
    mul_nonneg (tol_pos hq).le (Nat.cast_nonneg (α:=ℝ) l)]

theorem Chosen.first_bounds (hq : 0 < q) (hj : 20*j ≤ m) (hy : Typical p q j x) :
    FirstBounds W.initial M p q δ j := by
  have ht := g.high_count h
  have ha : 20*(j:ℝ) ≤ m := by exact_mod_cast hj
  refine ⟨?_,h.room,h.start,h.prefix_size,?_,g.parent_rule h,g.protected_pos,
    g.protected_lengths h (by omega),?_,g.free_count h hy,?_,g.vertex_count h,
    g.edge_count h,?_,?_,g.end_count h hq hy⟩
  · rw [g.vertices_eq]
    exact union_subset W.active
      (biUnion_subset.mpr fun e _ => (h.available e).trans W.available_active)
  · rw [g.differences_eq];exact subset_union_left
  · linarith only [abs_le.mp h.count,abs_le.mp hy.1,
      mul_nonneg (tol_pos hq).le (Nat.cast_nonneg (α:=ℝ) j)]
  · linarith only [h.count_pos,abs_le.mp hy.2.1,mul_le_mul_of_nonneg_left ha (tol_pos hq).le,
      mul_nonneg (tol_pos hq).le (Nat.cast_nonneg (α:=ℝ) j)]
  · linarith only [ht,h.high]
  push_cast
  linarith only [ht,h.pairs]

end RandomTree.Supply
