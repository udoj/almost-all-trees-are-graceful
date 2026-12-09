import Graceful.MissingSlots

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

variable {N l : ℕ} {V Q : Finset (Slot N)} {P : Bag N} {ζ C : ℝ}

theorem finish_tiling (hc : Covered V C ζ) (hr : 44*ζ*N ≤ 5*l)
    (hready : Ready P Q l) (ha : Placement.Supply Q V l ζ) :
    Tiled (bag V + (P + bag Q)) := by
  obtain ⟨_,W,hw,hp,hs,hc'⟩ := hc
  have hcard : W.card = 5*profile W 0 := by
    have hh := group_profile W
    rw [hs 1,hs 2] at hh
    simp [quota] at hh
    omega
  have hr' : 4*profile W 0 ≤ l := by
    have hz := congrArg (fun n : ℕ => (n:ℝ)) hcard
    push_cast at hz
    exact_mod_cast (show 4*(profile W 0:ℝ) ≤ (l:ℝ) by linarith only [hr,hc',hz])
  have hav : Available Q W l := by
    refine ⟨?_,ha.2⟩
    intro B hb hsize s hsw
    have hh : (B.card:ℝ) < 4*W.card := by exact_mod_cast hsize
    exact ha.1 B hb (by linarith only [hc',hh]) s (hw hsw)
  have ht : bag (V \ W) + bag W = bag V := sum_sdiff hw
  rw [← ht,add_assoc]
  exact hp.add (absorb hready hs hr' hav)

theorem reserve_cost (z : Size m K q ξ p) {a σ : ℝ}
    (ha : 0 < a) (hb : a < tol q*ξ/10^6) (hs : σ ≤ a)
    {R Q X : Slots m} (hm : Reserve.measured (Reserve.ordinarySlots U) Q R a (σ*((m+1:ℕ):ℝ)))
    (hc : U.card ≤ m+1) (hx : X.card ≤ 4804*(R.card+Q.card)) :
    ((X ∪ (R ∪ Q)).card:ℝ) ≤ tol q*K := by
  have hn := z.mpos
  have ht := tol_pos z.positive
  have hv := hm.total
  have hu : ((Reserve.ordinarySlots U).card:ℝ) ≤ ((m+1:ℕ):ℝ) := by
    exact_mod_cast (card_le_card (filter_subset Reserve.eligible U)).trans hc
  have h1 := card_union_le X (R ∪ Q)
  have h2 := card_union_le R Q
  have hh : ((X ∪ (R ∪ Q)).card:ℝ) ≤ 4805*((R.card:ℝ)+Q.card) := by
    exact_mod_cast (show (X ∪ (R ∪ Q)).card ≤ 4805*(R.card+Q.card) by omega)
  have hy : ((m+1:ℕ):ℝ) ≤ 2*m := by
    exact_mod_cast (show m+1 ≤ 2*m by have := z.N;omega)
  linarith only [hh,hv,mul_le_mul_of_nonneg_left hu ha.le,
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) (m+1)),
    mul_le_mul_of_nonneg_left hy ha.le,mul_lt_mul_of_pos_right hb hn,
    mul_le_mul_of_nonneg_left z.lower ht.le,mul_pos ha hn]

end RandomTree.Supply
