import Graceful.ShapeLayout

noncomputable section
namespace RandomTree.Shapes
open Finset SimpleGraph Function Prune Supply Supply.Box Screen Placement Colour
open scoped Classical
variable {N k t m r b d : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N}
    {A W : Finset (Fin N)} {q : ℝ} {p : Law Hue}

theorem costs (k b : ℕ) (hb : 1 ≤ b) :
    cap k b ≤ Prune.factor k*b ∧ cap k b*k+1 ≤ Prune.factor k*b ∧
    (cap k b+b)+2*k*((cap k b+b)*k) ≤ Prune.factor k*b := by
  let c := k+2
  have hc : k ≤ c := by unfold c;omega
  have h₀ : b ≤ c^3*b := Nat.le_mul_of_pos_left _ (by unfold c;positivity)
  have h₁ : c^3*b ≤ c^5*b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by unfold c;omega) (by decide))
  have h₂ : c^4*b ≤ c^5*b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by unfold c;omega) (by decide))
  have h₃ : cap k b+b ≤ 4*(c^3*b) := by unfold cap c at *;omega
  have h₄ := Nat.mul_le_mul h₃ hc
  rw [show 4*(c^3*b)*c=4*(c^4*b) by ring] at h₄
  have h₅ := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hc) h₄
  rw [show 2*c*(4*(c^4*b))=8*(c^5*b) by ring] at h₅
  have h₆ := (Nat.mul_le_mul_right k (Nat.le_add_right (cap k b) b)).trans h₄
  rw [show Prune.factor k*b=32*(c^5*b) by unfold Prune.factor c;ring]
  omega

theorem spend (hb : 1 ≤ b) (ho : Orderable G A W k) (ha : A ⊆ W)
    (hw : W.card-A.card ≤ cap k b+b) :
    expense G A W k ≤ Prune.factor k*b := by
  have h₁ := card_sdiff_add_card_eq_card ha
  have h₂ := card_sdiff_add_card_eq_card (internal_mono G ha)
  have h₃ := edge_loss ho ha
  apply le_trans _ (costs k b hb).2.2
  exact Nat.add_le_add (by omega : (W \ A).card ≤ cap k b+b)
    (Nat.mul_le_mul_left _ (le_trans (by omega : (internal G W \ internal G A).card ≤
      (W.card-A.card)*k) (Nat.mul_le_mul_right k hw)))

variable {H : SimpleGraph (V m)} {u : V m} {Λ : Layout H u k r b b (m+1) t}

theorem retained (h : Control Λ) (ht : H.IsTree) (hk : 10 ≤ k)
    (hb : 1 ≤ b) (hr : (r:ℝ) ≤ q*orderR m)
    (hq : 0 < q) (hm : 1 ≤ m) (hh : (Prune.factor k:ℝ)*b ≤ tol q/10000*orderR m) :
    Retained Λ q := by
  have ho : Orderable H Λ.forest.A Λ.cut.C k := by
    apply order ht u (Z:=∅) (by simp;omega)
    intro v hv ha hd
    obtain ⟨a,hs⟩ := h.border v hv ha hd
    exact ⟨a,fun i hi he => Or.inr (hs i hi he)⟩
  have hl := h.loss
  have he := edge_loss ho Λ.forest.inside
  have h₁ := (costs k b hb).1
  have h₂ := (costs k b hb).2.1
  have h₃ := Nat.mul_le_mul_right k hl
  have hu : (internal H Λ.cut.C).card+2*r = m+1-1 := Λ.cut.inner_size ht
  have hv : (Λ.cut.C.card:ℝ) ≤ Λ.forest.A.card + (Prune.factor k:ℝ)*b := by
    exact_mod_cast (show Λ.cut.C.card ≤ Λ.forest.A.card + Prune.factor k*b by omega)
  have hd : ((internal H Λ.cut.C).card:ℝ) ≤ (internal H Λ.forest.A).card+(Prune.factor k:ℝ)*b := by
    exact_mod_cast (show (internal H Λ.cut.C).card ≤ (internal H Λ.forest.A).card+Prune.factor k*b by omega)
  have hl' : orderR m ≤ (internal H Λ.forest.A).card+2*r+(Prune.factor k:ℝ)*b := by
    exact_mod_cast (show m+1 ≤ (internal H Λ.forest.A).card+2*r+Prune.factor k*b by omega)
  have hp := tol_pos hq
  have hN : orderR m ≤ 2*m := by exact_mod_cast (show m+1 ≤ 2*m by omega)
  have hv' := mul_le_mul_of_nonneg_left hN hp.le
  refine ⟨⟨?_,?_⟩,?_⟩
  · linarith only [hv,hh,hv',show 0 ≤ tol q*m by positivity]
  · linarith only [hd,hh,hv',show 0 ≤ tol q*m by positivity]
  linarith only [hl',hr,hh,show 0 ≤ tol q*orderR m by unfold orderR;positivity]

theorem funds (hc : CutBound q p k k d) (hq : 0 < q) :
    Prune.factor k*((m+1)/d) ≤ supply p k (m+1) ∧
    (Prune.factor k:ℝ)*(((m+1)/d:ℕ):ℝ) ≤ tol q/10000*orderR m := by
  have hd : (d:ℝ)*(((m+1)/d:ℕ):ℝ) ≤ orderR m := by exact_mod_cast Nat.mul_div_le (m+1) d
  have step (a : ℝ) (ha : 0 ≤ a) (hb : (Prune.factor k:ℝ) ≤ a*d) :
      (Prune.factor k:ℝ)*(((m+1)/d:ℕ):ℝ) ≤ a*orderR m :=
    (mul_le_mul_of_nonneg_right hb (by positivity)).trans (by rw [mul_assoc];gcongr)
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_mul]
    exact step _ (by unfold Prune.rate;exact div_nonneg (pow_nonneg (p.pos _) _) (by norm_num)) hc.greedy
  exact step _ (div_nonneg (tol_pos hq).le (by norm_num)) hc.loss

end RandomTree.Shapes
