import Graceful.TripleEncoding
import Graceful.Protected

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

variable {x : Index m → Hue} {B E V : Slots m} {ρ : ℝ}

theorem Close.relax (h : Close K (ρ/2) V x) (hr : 0 < ρ) : Close K ρ V x := by
  obtain ⟨hv,y,D,hy,he,hd⟩ := h
  refine ⟨hv,y,D,hy,he,hd.full.trans ?_,fun t ht => (hd.ends t ht).trans ?_⟩
  · rw [show ((m+1:ℕ):ℝ)-1 = m by push_cast;ring]
    gcongr;linarith
  gcongr;linarith

theorem safe_depth (hm : 20 ≤ m) {i : Slot (m+1)} (hi : Reserve.Safe i) :
    m ≤ 20*Placement.depth (atSlot m i) := by
  cases i with
  | parent a | pos a =>
    simp [Reserve.Safe,atSlot,draw,Placement.depth] at hi ⊢
    omega
  | diff d =>
    simp only [Reserve.Safe] at hi
    rw [at_diff (by omega : d ≤ m)]
    simp [Placement.depth,lab_val (by omega : d ≤ m)]
    omega

theorem spent_ends (hm : 20 ≤ m) (hr : 0 < ρ)
    (hE : ∀ i ∈ E, Reserve.Safe i) (he : (E.card:ℝ) ≤ ρ*m/20)
    (t : ℕ) : ((editsAt K t (E.image (atSlot m))).card:ℝ) ≤ ρ*t := by
  by_cases h : m ≤ 20*t
  · have hc := (card_filter_le (E.image (atSlot m))
      (fun i => live K i ∧ Placement.depth i ≤ t)).trans card_image_le
    refine (Nat.cast_le.mpr hc).trans (he.trans ?_)
    have hh : (m:ℝ) ≤ 20*t := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_left hh hr.le]
  suffices editsAt K t (E.image (atSlot m)) = ∅ by rw [this,card_empty,Nat.cast_zero];positivity
  apply eq_empty_of_forall_not_mem
  intro j hj
  obtain ⟨hi,_,hd⟩ := mem_filter.mp hj
  obtain ⟨i,hiE,rfl⟩ := mem_image.mp hi
  have := safe_depth hm (hE i hiE)
  omega

theorem Close.spend (h : Close K (ρ/2) V x) (hm : 20 ≤ m) (hk : K ≤ m) (hr : 0 < ρ)
    (hs : B ∪ E ⊆ V) (hE : ∀ i ∈ E, Reserve.Safe i)
    (hb : (B.card:ℝ) ≤ ρ*K/2) (he : (E.card:ℝ) ≤ ρ*m/20) :
    Close K ρ (V \ (B ∪ E)) x := by
  obtain ⟨hv,y,D,hy,hxy,hd⟩ := h
  obtain ⟨z,hz,hyz⟩ := repaint hy hs
  let J := (B ∪ E).image (atSlot m)
  refine ⟨sdiff_subset.trans hv,z,D ∪ J,hz,?_,?_,?_⟩
  · intro i hi
    rw [mem_union,not_or] at hi
    exact (hxy i hi.1).trans (hyz i hi.2)
  · have hc : (J.card:ℝ) ≤ (B.card:ℝ)+E.card := by
      exact_mod_cast card_image_le.trans (card_union_le B E)
    rw [filter_union,show ((m+1:ℕ):ℝ)-1 = m by push_cast;ring]
    have ha := hd.full
    rw [show ((m+1:ℕ):ℝ)-1 = m by push_cast;ring] at ha
    have hv' : (((D.filter (live K)) ∪ J.filter (live K)).card:ℝ) ≤
        ((D.filter (live K)).card:ℝ) + J.card := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left (card_filter_le _ _) _)
    linarith only [hv',hc,ha,hb,he,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hr.le,
      mul_nonneg hr.le (Nat.cast_nonneg (α:=ℝ) m)]
  intro t ht
  have hb' : ((editsAt K t (B.image (atSlot m))).card:ℝ) ≤ ρ*K/2 :=
    le_trans (Nat.cast_le.mpr ((card_filter_le _ _).trans card_image_le)) hb
  have hj : ((editsAt K t (D ∪ J)).card:ℝ) ≤ ((editsAt K t D).card:ℝ) +
      (((editsAt K t (B.image (atSlot m))).card:ℝ) + (editsAt K t (E.image (atSlot m))).card) := by
    simp only [editsAt,J,image_union,filter_union]
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
  linarith only [hj,hd.ends t ht,hb',spent_ends (K:=K) hm hr hE he t,
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hr.le,
    mul_nonneg hr.le (Nat.cast_nonneg (α:=ℝ) t)]

end RandomTree.Supply
