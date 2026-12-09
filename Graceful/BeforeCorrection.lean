import Graceful.CorrectionCost

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

open Prune Prune.Periodic Reserve
variable {V T S : Slots m} {x : Index m → Hue} {δ : ℝ}
    {n : ℕ} {G : SimpleGraph (Fin (m+1))} {z : Fin (m+1)} {H : Start G z}
    {Q : Finset (Fin (m+1))} {W : Prefix H Q n}

theorem allowance_before (hq : 0 < q) (hk : K ≤ m) (hv : Close K (tol q/2) V x)
    (ht : 4*(T.card:ℝ) ≤ tol q*K/2) (hu : 4*(U.card:ℝ) ≤ tol q*m/20) :
    (missing K V x).card + 4*T.card + 4*U.card ≤ allowance q (m+1) := by
  have hr := tol_pos hq
  have hc := (miss_limits (hv.relax hr)).1
  have hs := (tol_bounds q).2.2.1
  apply Nat.le_floor
  push_cast
  unfold Reserve.rate at hs
  linarith only [hc,ht,hu,hr,hs,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) m),
    mul_nonneg hr.le (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hr.le]

theorem keep_before (hk : 20*K ≤ m) (i : Slot (m+1))
    (h : Periodic.Middle (Nat.succ_pos m) x i) (hd : i ∉ missing K V x) : i ∈ V := by
  by_contra hn
  apply hd
  refine mem_filter.mpr ⟨?_,h.1.2,hn⟩
  have hs := h.1.1
  cases i <;> simp [Screen.domain,Safe] at hs ⊢;omega

structure Corrections (W : Prefix H Q n) (S T U : Slots m)
    (p : Law Hue) (x : Index m → Hue) (q δ : ℝ) (K : ℕ) : Prop where
  room : 128*n+100 ≤ m+1
  sub : T ∪ U ⊆ S
  high : Targets p δ n T
  excess : ∀ i ∈ U, ∃ a, i = pos a ∧ x (false,a) ≠ 1
  ends : EndsKept W T S x
  few_high : 4*(T.card:ℝ) ≤ tol q*K/2
  few_excess : 4*(U.card:ℝ) ≤ tol q*m/20
  near : Close K (tol q/2) (S \ (T ∪ U)) x

theorem Corrections.correct (c : Corrections W S T U p x q δ K)
    (hq : 0 < q) (hk : 20*K ≤ m) (hy : routes q x) (hd : SpareDraw p δ x) :
    ∃ F ⊆ S, Tiled (bag F) ∧ Close K (tol q) (S \ F) x := by
  let V := S \ (T ∪ U)
  let D := missing K V x
  have hm := c.room
  have hh : D.card + 4*T.card + 4*U.card ≤ allowance q (m+1) :=
    allowance_before hq (by omega) c.near c.few_high c.few_excess
  have hkeep : ∀ i, Periodic.Middle (Nat.succ_pos m) x i → i ∉ D → i ∈ V :=
    keep_before hk
  have hend : EndsKept W T V x := by
    intro k h h0 h1 h2 s a ha hb hl hc
    refine mem_sdiff.mpr ⟨c.ends k h h0 h1 h2 s a ha hb hl hc,?_⟩
    intro hu
    rcases mem_union.mp hu with ht|ht
    · obtain ⟨_,he,_⟩ := c.high _ ht
      cases he
    obtain ⟨b,he,hb'⟩ := c.excess _ ht
    cases he
    exact hb' hc
  obtain ⟨B,hb,hbc,hbt⟩ := pack_high W hm (Nat.succ_pos m) hy hd c.high
    (D:=D) (le_trans (Nat.le_add_right _ _) hh) hkeep hend
  have hbc' := card_union_le D B
  obtain ⟨E,he,hec,het⟩ := pack_positions (Nat.succ_pos m) hy c.excess
    (D:=D ∪ B) (S:=V \ B) (by omega) (by
      intro i hi hn
      rw [mem_union,not_or] at hn
      exact mem_sdiff.mpr ⟨hkeep i hi hn.1,hn.2⟩)
  have hbs : B ⊆ V := hb.trans (filter_subset _ _)
  have hes : E ⊆ V \ B := he.trans (filter_subset _ _)
  have hsub : B ∪ E ⊆ V := union_subset hbs (hes.trans sdiff_subset)
  have htu : Disjoint T U := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,rfl,_⟩ := c.high _ hi
    obtain ⟨_,he',_⟩ := c.excess _ hj
    cases he'
  have hdis : Disjoint (T ∪ B) (U ∪ E) := by
    apply disjoint_left.mpr
    intro i hi hj
    rcases mem_union.mp hi with ht|ht <;> rcases mem_union.mp hj with hu|hu
    · exact disjoint_left.mp htu ht hu
    · exact (mem_sdiff.mp (mem_sdiff.mp (hes hu)).1).2 (mem_union_left _ ht)
    · exact (mem_sdiff.mp (hbs ht)).2 (mem_union_right _ hu)
    exact (mem_sdiff.mp (hes hu)).2 ht
  have hid : (T ∪ B) ∪ (U ∪ E) = (T ∪ U) ∪ (B ∪ E) := by
    ext i;simp only [mem_union];tauto
  refine ⟨(T ∪ B) ∪ (U ∪ E),?_,?_,?_⟩
  · rw [hid];exact union_subset c.sub (hsub.trans sdiff_subset)
  · rw [bag_of_disjoint hdis];exact hbt.add het
  rw [hid,show S \ ((T ∪ U) ∪ (B ∪ E)) = V \ (B ∪ E) by ext i;simp only [V,mem_sdiff,mem_union];tauto]
  apply c.near.spend (by omega) (by omega) (tol_pos hq) hsub
    (fun i hi => (mem_filter.mp (he hi)).2.1.1)
  · simpa [hbc] using c.few_high
  simpa [hec] using c.few_excess

end RandomTree.Supply
