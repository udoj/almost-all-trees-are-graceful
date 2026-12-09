import Graceful.DifferenceLoss

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

open Prune Prune.Periodic
variable {k s b t d n j : ℕ} {G : SimpleGraph (Fin (m+1))} {z : Fin (m+1)}
    {Λ : Layout G z k r s b K t} {Q : Finset (Label m)} {W : Prefix Λ.first Q n}
    {x : Index m → Hue} {δ : ℝ} {M : Matched Λ d x}
    {A : Assigned M} {F : Filled A.next}

theorem FirstBounds.error (h : FirstBounds W M p q δ j) (hq : 0 < q)
    (F : Filled A.next) :
    Error j (tol q/2) (filledCore F).A ((filledCore F).P ∩ originalP x)
      ((filledCore F).D ∩ Icc 1 (m-j)) x := by
  intro l hl hm
  have ha : ((changes (filledCore F).A (originalA x)).card:ℝ) ≤ tol q/2*l := by
    linarith only [h.parent_error hq F,
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (tol_pos hq).le,
      mul_nonneg (tol_pos hq).le (Nat.cast_nonneg (α:=ℝ) l)]
  exact ⟨(Nat.cast_le.mpr (card_filter_le _ _)).trans ha,
    (Nat.cast_le.mpr (card_filter_le _ _)).trans ha,
    h.position_error hq F hl (filter_subset _ _) (fun _ hi => .inl (mem_filter.mp hi).2),
    h.position_error hq F hl (filter_subset _ _) (fun _ hi => .inr (mem_filter.mp hi).2),
    h.diff_error hq F hl hm⟩

theorem FirstBounds.corrections (h : FirstBounds W M p q δ j) (hq : 0 < q)
    (hj : 20*j ≤ m) (F : Filled A.next) :
    Corrections W (filledCore F).resources (over (m:=m) j (filledCore F).D)
      (excessSet (filledCore F) x) p x q δ j := by
  refine corrections_of_error hq (by omega) h.room (h.targets hj F) (h.ends_kept F _)
    ?_ (h.excess_cost hq hj F) (h.error hq F)
  apply le_trans _ h.few
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Nat.cast_le.mpr (card_le_card (image_subset_image (filter_subset_filter _ (still_free F))))

end RandomTree.Supply
