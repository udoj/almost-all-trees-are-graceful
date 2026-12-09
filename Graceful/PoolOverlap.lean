import Graceful.RareProjection

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

variable {i l : ↥U}

theorem rn (hm : 1 ≤ m) (l : ↥U) : 0 < (radius m l.val:ℝ) := by
  have h : 0 < radius m l.val := by cases l.val <;> simp only [radius] <;> omega
  exact_mod_cast h

theorem projection (hm : 1 ≤ m) (hi : i ∈ (regular U)ᶜ) (hl : l ∈ regular U)
    (hk : 10000 ≤ width m i.val) (h : (marginal (family U i) l).Nonempty) :
    width m i.val ≤ 4*radius m l.val ∧
    (marginal (family U i) l).card * radius m l.val ≤ 2*width m i.val*m := by
  have hne : i ≠ l := by rintro rfl; exact mem_compl.mp hi hl
  obtain ⟨d,hd,hh⟩ := rare hi
  rw [hd,width] at hk ⊢
  by_cases hp : ∃ x, l.val = pos x
  · obtain ⟨x,hx⟩ := hp
    obtain ⟨e,he⟩ := h
    obtain ⟨_,_,hr,hu⟩ := label_projection hd hne hh hx hk he
    refine ⟨hu,?_⟩
    have hu' := projection_at_pos hd hne hh hx hk
    exact (Nat.mul_le_mul (show (marginal (family U i) l).card ≤ 2*m by omega) hr).trans
      (by apply le_of_eq; ring)
  push_neg at hp
  have hr : radius m l.val = m := by
    cases he : l.val with
    | pos x => exact (hp x he).elim
    | _ => rfl
  rw [hr]
  exact ⟨by omega,Nat.mul_le_mul_right _ ((projection_away hd hne hp).trans (by omega))⟩

theorem density_pos (h : 0 < q) : 0 < density q := by unfold density; positivity

variable (a : Size m K q ξ p) (hs : U ⊆ Screen.domain (m+1) K)
include a hs

theorem Size.nearby (l : ↥U) :
    (((regular U)ᶜ).filter (fun i => width m i.val ≤ 4*radius m l.val)).card ≤
      4*radius m l.val := by
  refine le_trans ?_ (show (Icc 1 (4*radius m l.val)).card ≤ 4*radius m l.val by
    rw [Nat.card_Icc];omega)
  apply card_le_card_of_injOn (fun i : ↥U => width m i.val)
  · intro i hi
    exact mem_Icc.mpr ⟨le_trans (by have := a.length;omega : 1 ≤ K)
      (width_large a hs i),(mem_filter.mp hi).2⟩
  intro i hi j hj he
  obtain ⟨d,hd,_⟩ := rare (mem_filter.mp hi).1
  obtain ⟨e,he',_⟩ := rare (mem_filter.mp hj).1
  have hd1 := (within_domain hs hd).2
  have he1 := (within_domain hs he').2
  dsimp only at he
  rw [hd,he',width,width] at he
  exact Subtype.ext (by rw [hd,he',show d = e by omega])

variable (ha : ManyArms U q) (hp : ManyPairs U K q)
include ha hp

theorem Size.overlap_term (hi : i ∈ (regular U)ᶜ) (hl : l ∈ regular U) :
    freq (family U i) l ≤
      if width m i.val ≤ 4*radius m l.val then 2/(density q*radius m l.val) else 0 := by
  have hm : 1 ≤ m := (by have := a.N;omega)
  have hn := rn hm l
  have hd := density_pos a.positive
  by_cases h : (marginal (family U i) l).Nonempty
  · obtain ⟨hx,hc⟩ := projection hm hi hl (a.length.trans (width_large a hs i)) h
    rw [if_pos hx,freq]
    have h1 : ((marginal (family U i) l).card:ℝ)*radius m l.val ≤
        2*width m i.val*m := by exact_mod_cast hc
    have h2 := a.pool_size ha hp hs i
    have hw := (a.length.trans (width_large a hs i))
    have h3 : 0 < (width m i.val:ℝ) := by exact_mod_cast (show 0 < width m i.val by omega)
    have h4 := a.mpos
    have h5 : 0 < ((family U i).card:ℝ) := lt_of_lt_of_le (by positivity) h2
    apply (div_le_div_iff₀ h5 (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left h1 hd.le,h2]
  rw [freq,not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_div]
  split <;> positivity

theorem Size.overlap (l : ↥U) (hl : l ∈ regular U) :
    ∑ i ∈ (regular U)ᶜ, freq (family U i) l ≤ 4/density5 q := by
  have hn := rn (by have := a.N;omega) l
  have hd := density_pos a.positive
  have hb := Placement.density_pos a.positive
  refine (sum_le_sum (fun i hi => a.overlap_term hs ha hp hi hl)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (a.nearby hs l)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hc
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2/(density q*radius m l.val))).trans ?_
  have h : 8*density5 q ≤ 4*density q := by
    unfold density5 density
    linarith only [pow_le_pow_of_le_one a.positive.le a.qle (by decide : 4 ≤ 5),
      pow_nonneg a.positive.le 4]
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) hb).mpr
  linarith only [mul_le_mul_of_nonneg_right h hn.le]

end RandomTree.Supply
