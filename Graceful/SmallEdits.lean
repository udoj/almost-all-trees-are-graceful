import Graceful.UniformCompletion

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

variable {ρ : ℝ} {x : Index m → Hue}

def Close (K : ℕ) (ρ : ℝ) (U : Slots m) (x : Index m → Hue) :=
  U ⊆ Screen.domain (m+1) K ∧ ∃ y D, encodes (Nat.succ_pos m) U y ∧
    (∀ j ∉ D, x j = y j) ∧ SparseEdits K ρ D

def tol (q : ℝ) := min ((accuracy q)^2/4) (min (tolerance q (accuracy q)/4)
  (min (Reserve.rate q/20) (q^2/100)))

theorem tol_pos (hq : 0 < q) : 0 < tol q := by
  have := accuracy_pos hq
  unfold tol tolerance Reserve.rate
  positivity

theorem tol_bounds (q : ℝ) :
    tol q ≤ (accuracy q)^2/4 ∧ 4*tol q ≤ tolerance q (accuracy q) ∧
    20*tol q ≤ Reserve.rate q ∧ 100*tol q ≤ q^2 := by
  have hi : tol q ≤ min ((accuracy q)^2/4) (min (tolerance q (accuracy q)/4)
      (min (Reserve.rate q/20) (q^2/100))) := le_rfl
  simp only [le_min_iff] at hi
  exact ⟨hi.1,by linarith only [hi.2.1],by linarith only [hi.2.2.1],by linarith only [hi.2.2.2]⟩

theorem tol_range (hq : 0 < q) (hx : 0 < ξ) (ht : ξ < tol q) : RangeOK q ξ :=
  ⟨hx,ht.le.trans (tol_bounds q).1,by linarith only [ht,tol_pos hq,(tol_bounds q).2.1]⟩

theorem Close.allowed (h : Close K (tol q) U x) (hq : 0 < q) :
    Allowed K q (accuracy q) (Screen.domain (m+1) K) U x := by
  have hh : tol q ≤ tolerance q (accuracy q) := by linarith only [tol_pos hq,(tol_bounds q).2.1]
  obtain ⟨hu,y,D,h1,h2,h3⟩ := h
  refine ⟨hu,Nat.succ_pos m,y,D,h1,h2,h3.full.trans ?_,fun t ht => (h3.ends t ht).trans ?_⟩
  · gcongr
    · push_cast; linarith [Nat.cast_nonneg (α:=ℝ) m]
  gcongr

theorem repaint {B : Slots m} {y : Index m → Hue} (h : encodes (Nat.succ_pos m) U y)
    (hb : B ⊆ U) : ∃ z, encodes (Nat.succ_pos m) (U \ B) z ∧
      ∀ j ∉ B.image (atSlot m), y j = z j := by
  let z : Index m → Hue := fun j => if j ∈ B.image (atSlot m) then 2 else y j
  refine ⟨z,?_,fun i hi => (if_neg hi).symm⟩
  intro i
  change i ∈ U \ B ↔ inRange i ∧ z (atSlot m i) = tint i
  by_cases hi : atSlot m i ∈ B.image (atSlot m)
  · have hz : z (atSlot m i) ≠ tint i := by
      rw [show z (atSlot m i) = 2 from if_pos hi]
      cases i <;> simp [tint]
    rw [iff_false_intro (show ¬ (inRange i ∧ z (atSlot m i) = tint i) from fun e => hz e.2)]
    rw [iff_false]
    intro hm
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hm
    obtain ⟨l,hl,he⟩ := mem_image.mp hi
    obtain ⟨h1,h2⟩ := (h i).mp hu
    obtain ⟨h3,h4⟩ := (h l).mp (hb hl)
    have ht : tint l = tint i := h4.symm.trans ((congrArg y he).trans h2)
    exact hn (draw_inj h3 h1 he ht ▸ hl)
  have hin : i ∉ B := fun hh => hi (mem_image_of_mem _ hh)
  rw [show z (atSlot m i) = y (atSlot m i) from if_neg hi,mem_sdiff,and_iff_left hin]
  exact h i

theorem Close.remove (h : Close K (tol q) U x) (hq : 0 < q) (hk : K ≤ m)
    {B : Slots m} (hb : B ⊆ U) (hc : (B.card:ℝ) ≤ tol q*K) :
    Allowed K q (accuracy q) (Screen.domain (m+1) K) (U \ B) x := by
  obtain ⟨hu,y,D,h1,h2,h3⟩ := h
  obtain ⟨z,hz,hz'⟩ := repaint h1 hb
  let J := B.image (atSlot m)
  have hj : (J.card:ℝ) ≤ tol q*K := (Nat.cast_le.mpr card_image_le).trans hc
  have hh (P : Index m → Prop) [DecidablePred P] :
      (((D ∪ J).filter P).card:ℝ) ≤ (D.filter P).card + tol q*K := by
    rw [filter_union]
    have hi := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le (D.filter P) (J.filter P))
    rw [Nat.cast_add] at hi
    exact hi.trans (add_le_add le_rfl ((Nat.cast_le.mpr (card_filter_le _ _)).trans hj))
  refine ⟨sdiff_subset.trans hu,Nat.succ_pos m,z,D ∪ J,hz,?_,?_,?_⟩
  · intro j hj'
    rw [mem_union,not_or] at hj'
    exact (h2 j hj'.1).trans (hz' j hj'.2)
  · refine (hh (live K)).trans ?_
    have h0 : ((m+1:ℕ):ℝ)-1 = m := by push_cast;ring
    have ht := h3.full
    rw [h0] at ht ⊢
    linarith only [ht,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (tol_pos hq).le,
      mul_le_mul_of_nonneg_right (tol_bounds q).2.1 (Nat.cast_nonneg (α:=ℝ) m),
      mul_nonneg (tol_pos hq).le (Nat.cast_nonneg (α:=ℝ) m)]
  intro t ht
  refine (hh (fun j => live K j ∧ Placement.depth j ≤ t)).trans ?_
  refine (add_le_add (h3.ends t ht) le_rfl).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (tol_pos hq).le,
    mul_le_mul_of_nonneg_right (tol_bounds q).2.1 (Nat.cast_nonneg (α:=ℝ) t),
    mul_nonneg (tol_pos hq).le (Nat.cast_nonneg (α:=ℝ) t)]

end RandomTree.Supply
