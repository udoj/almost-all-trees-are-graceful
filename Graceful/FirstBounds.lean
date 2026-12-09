import Graceful.CoreCompletion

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

def leftOver (M : Matched Λ d x) := Icc 1 m \ lengths G M.A M.f

/-- Conditions on the partial labelling immediately after the first matching. -/
structure FirstBounds (W : Prefix Λ.first Q n) (M : Matched Λ d x)
    (p : Law Hue) (q δ : ℝ) (j : ℕ) : Prop where
  active : M.A ⊆ Λ.active
  room : 128*n+100 ≤ m+1
  start : 2000 ≤ 4+28*n
  prefix_size : (W.X.pos.card:ℝ) ≤ tol q*j/20
  initial : W.X.dif ⊆ lengths G M.A M.f
  parents : ∀ v ∈ M.A, M.f v ∈ originalA x → v ∈ Λ.sites.parents ∨ M.f v ∈ W.X.pos
  protected_pos : ∀ a ∈ originalP x, a ∈ M.A.image M.f → a ∈ W.X.pos
  saved : originalD j x ⊆ leftOver M
  parent_count : (r:ℝ) ≤ (originalA x).card + tol q*j/20
  free : ((originalA x \ M.A.image M.f).card:ℝ) ≤ b + tol q*j/20
  pos_count : 2*(r:ℝ) ≤ (originalP x).card + tol q*m/400
  vertices : ((Λ.cut.C \ M.A).card:ℝ) ≤ tol q*m/400
  edges : ((internal G Λ.cut.C \ internal G M.A).card:ℝ) ≤ tol q*m/400
  few : 4*((over (m:=m) j (leftOver M)).card:ℝ) ≤ tol q*j/2
  pairs : 2*((4*(over (m:=m) j (leftOver M)).card:ℕ):ℝ) + δ ≤
    (p.mass 1)^2*(((4+28*n)/840:ℕ):ℝ)
  ends : ∀ l, j ≤ l → l ≤ m →
    ((top m l ((leftOver M ∩ Icc 1 (m-j)) \ originalD j x)).card:ℝ) ≤ tol q*l/4

def filledCore (F : Filled A.next) := Λ.cut.core F.g F.zero

theorem filled_balance (F : Filled A.next) :
    ∀ i, profile (filledCore F).resources i = quota r i := by
  refine Core.profile_resources ?_ F.counts.1 F.counts.2
  have hi : Set.InjOn (filledCore F).f ↑(filledCore F).C := F.ext.ok.inj
  rw [Core.A,card_image_of_injOn (hi.mono (filledCore F).inside)]
  exact Λ.sites.pcount

theorem filled_parent_card (F : Filled A.next) : (filledCore F).A.card = r := by
  have hi : Set.InjOn (filledCore F).f ↑(filledCore F).C := F.ext.ok.inj
  rw [Core.A,card_image_of_injOn (hi.mono (filledCore F).inside)]
  exact Λ.sites.pcount

theorem missed_card {α : Type} [DecidableEq α] (S T : Finset α) :
    ((S \ T).card:ℝ) + T.card = (T \ S).card + (S.card:ℝ) := by
  exact_mod_cast (card_sdiff_add_card S T).trans
    ((congrArg Finset.card (union_comm S T)).trans (card_sdiff_add_card T S).symm)

theorem FirstBounds.free_left (h : FirstBounds W M p q δ j) (hq : 0 < q) (A : Assigned M) :
    ((originalA x \ A.next.A.image A.next.f).card:ℝ) ≤ tol q*j/20 := by
  have hr := tol_pos hq
  have hcard : (originalA x \ A.next.A.image A.next.f).card =
      (originalA x \ M.A.image M.f).card - b := A.unused
  rw [hcard]
  by_cases hb : b ≤ (originalA x \ M.A.image M.f).card
  · rw [Nat.cast_sub hb]
    linarith only [h.free]
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge hb),Nat.cast_zero]
  positivity

theorem FirstBounds.parent_error (h : FirstBounds W M p q δ j) (hq : 0 < q)
    (F : Filled A.next) :
    ((changes (filledCore F).A (originalA x)).card:ℝ) ≤ tol q*j/4 := by
  have hsub : originalA x \ (filledCore F).A ⊆
      (originalA x \ A.next.A.image A.next.f) ∪ W.X.pos := by
    intro a ha
    obtain ⟨hy,hn⟩ := mem_sdiff.mp ha
    by_cases hu : a ∈ A.next.A.image A.next.f
    · apply mem_union_right
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      have hnp : v ∉ Λ.sites.parents := fun hv' => hn
        (mem_image.mpr ⟨v,hv',F.ext.agree hv⟩)
      rcases mem_union.mp (A.only hv) with hm|hf
      · rw [A.same hm] at hy ⊢
        exact (h.parents v hm hy).resolve_left hnp
      exact (hnp (Λ.subset hf)).elim
    exact mem_union_left _ (mem_sdiff.mpr ⟨hy,hu⟩)
  have h1 := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hsub).trans (card_union_le _ _))
  have h2 := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le
    ((filledCore F).A \ originalA x) (originalA x \ (filledCore F).A))
  have h3 := missed_card (filledCore F).A (originalA x)
  rw [filled_parent_card] at h3
  rw [Nat.cast_add] at h1 h2
  unfold changes
  linarith only [h1,h2,h3,h.free_left hq A,h.parent_count,h.prefix_size]

end RandomTree.Supply
