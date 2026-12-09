import Graceful.FirstBounds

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

theorem FirstBounds.spent_pos (h : FirstBounds W M p q δ j)
    (F : Filled A.next) (a : Label m) (ha : a ∈ originalP x \ (filledCore F).P) :
    a ∈ W.X.pos ∨ (a ∈ (Λ.cut.C \ M.A).image F.g ∧ a ∈ Prune.middle (m+1)) := by
  obtain ⟨hp,hn⟩ := mem_sdiff.mp ha
  have hv : a ∈ Λ.cut.C.image F.g :=
    Classical.byContradiction fun hx => hn (mem_sdiff.mpr ⟨mem_univ _,hx⟩)
  obtain ⟨v,hv',rfl⟩ := mem_image.mp hv
  by_cases hu : v ∈ A.next.A
  · have hu' : F.g v ∈ A.next.A.image A.next.f :=
      mem_image.mpr ⟨v,hu,(F.ext.agree hu).symm⟩
    rcases mem_union.mp (A.colours hu') with h₁|h₁
    · exact .inl (h.protected_pos _ hp h₁)
    exact ((by decide : (1:Hue) ≠ 0) (((mem_filter.mp hp).2).symm.trans (mem_filter.mp h₁).2)).elim
  exact .inr ⟨mem_image.mpr ⟨v,mem_sdiff.mpr ⟨hv',fun e => hu (A.contains e)⟩,rfl⟩,
    (mem_filter.mp (F.ext.pos _ hv' hu)).1⟩

theorem FirstBounds.position_total (h : FirstBounds W M p q δ j) (F : Filled A.next) :
    ((originalP x \ (filledCore F).P).card:ℝ) ≤ tol q*j/20 + tol q*m/400 := by
  have hs : originalP x \ (filledCore F).P ⊆ W.X.pos ∪ (Λ.cut.C \ M.A).image F.g := by
    intro a ha
    exact mem_union.mpr ((h.spent_pos F _ ha).imp_right And.left)
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  exact le_trans (by exact_mod_cast hc) (add_le_add h.prefix_size h.vertices)

theorem FirstBounds.excess_cost (h : FirstBounds W M p q δ j) (hq : 0 < q)
    (hk : 20*j ≤ m) (F : Filled A.next) :
    4*((excessSet (filledCore F) x).card:ℝ) ≤ tol q*m/20 := by
  have ht := missed_card (filledCore F).P (originalP x)
  have hh : (filledCore F).P.card = 2*r := F.counts.1
  have hu : (excessSet (filledCore F) x).card ≤ ((filledCore F).P \ originalP x).card := by
    refine card_image_le.trans (card_le_card ?_)
    intro a ha
    simp [originalP] at ha ⊢
    exact ha
  rw [hh,Nat.cast_mul,Nat.cast_ofNat] at ht
  have hm : 20*(j:ℝ) ≤ m := by exact_mod_cast hk
  linarith only [ht,h.pos_count,h.position_total F,Nat.cast_le (α:=ℝ) |>.mpr hu,
    mul_le_mul_of_nonneg_left hm (tol_pos hq).le,
    mul_nonneg (tol_pos hq).le (Nat.cast_nonneg (α:=ℝ) m)]

theorem FirstBounds.position_error (h : FirstBounds W M p q δ j) (hq : 0 < q)
    (F : Filled A.next) {l : ℕ} (hl : j ≤ l) {Z : Finset (Label m)}
    (hz : Z ⊆ changes ((filledCore F).P ∩ originalP x) (originalP x))
    (he : ∀ a ∈ Z, a.val ≤ l ∨ m-a.val ≤ l) : (Z.card:ℝ) ≤ tol q/2*l := by
  have hs : Z ⊆ originalP x \ (filledCore F).P := by
    intro i hi
    have hh := hz hi
    simp only [changes,mem_union,mem_inter,mem_sdiff] at hh ⊢
    tauto
  have hu := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hl) (tol_pos hq).le
  have ht := mul_nonneg (tol_pos hq).le (Nat.cast_nonneg (α:=ℝ) l)
  by_cases hm : m ≤ 8*l
  · have hm' : (m:ℝ) ≤ 8*l := by exact_mod_cast hm
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ((h.position_total F).trans ?_)
    linarith only [hu,ht,mul_le_mul_of_nonneg_left hm' (tol_pos hq).le]
  have hh := h.room
  have hc : Z ⊆ W.X.pos := by
    intro a ha
    rcases h.spent_pos F a (hs ha) with h'|⟨_,h'⟩
    · exact h'
    have := (mem_filter.mp h').2
    have := he a ha
    omega
  refine (Nat.cast_le.mpr (card_le_card hc)).trans (h.prefix_size.trans ?_)
  linarith only [hu,ht]

theorem FirstBounds.ends_kept (h : FirstBounds W M p q δ j) (F : Filled A.next) (T : Slots m) :
    EndsKept W T (filledCore F).resources x := by
  intro i _ _ _ hi v a _ ha hp hx
  have hh : a ∈ (filledCore F).P := by
    by_contra hu
    have hm := (h.spent_pos F a (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ a,hx⟩,hu⟩)).resolve_left hp
    have := (mem_filter.mp hm.2).2
    cases v <;> simp [offsetAt] at ha <;> omega
  exact mem_union_right _ (mem_union_left _ (mem_image_of_mem pos hh))

end RandomTree.Supply
