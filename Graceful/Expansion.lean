import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Pi

/-! A finite expansion lemma for the reserve. No asymptotic estimates are needed. -/
noncomputable section
namespace RandomTree.Reserve
open Finset
open scoped Classical
variable {V W : Type} {m r k : ℕ}

theorem exp_one : Real.exp 1 ≤ 4 := by
  have h := Real.add_one_le_exp (-(1:ℝ)/2)
  have hb : (1:ℝ)/4 ≤ Real.exp (-1) := by
    rw [show (-1:ℝ) = -1/2 + -1/2 by ring,Real.exp_add]
    nlinarith
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at hb
  linarith

theorem choose_scaled (hm : m ≤ 2*r) (hr : 0 < r) :
    (m.choose k:ℝ) * ((k:ℝ)/r)^k ≤ (16:ℝ)^k := by
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  by_cases hk : k ≤ m
  · calc
      _ ≤ ((k:ℝ)/r + 1)^m := by
        rw [add_pow,mul_comm]
        simpa only [one_pow,mul_one] using
          (single_le_sum (f:=fun l => ((k:ℝ)/r)^l * 1^(m-l) * (m.choose l:ℝ))
            (fun _ _ => by positivity) (show k ∈ range (m+1) by rw [mem_range];omega))
      _ ≤ Real.exp ((k:ℝ)/r)^m :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ ≤ Real.exp ((k:ℝ)*2) := by
        rw [← Real.exp_nat_mul,Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ hp]
        have hu : (m:ℝ) ≤ 2*r := by exact_mod_cast hm
        linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) k)]
      _ ≤ (16:ℝ)^k := by
        rw [Real.exp_nat_mul]
        apply pow_le_pow_left₀ (Real.exp_pos _).le
        rw [show (2:ℝ) = 1 + 1 by norm_num,Real.exp_add]
        nlinarith [exp_one,Real.exp_pos 1]
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
  positivity

theorem union_estimate (hm : m ≤ 2*r) (hr : 0 < r) (hk : 4*k ≤ 3*r) :
    (m.choose k:ℝ) * r.choose k * (((k:ℝ)/r)^32)^k ≤ ((1:ℝ)/4)^k := by
  let p : ℝ := (k:ℝ)/r
  have hp : 0 ≤ p := by unfold p; positivity
  have hu : p ≤ 3/4 := by
    unfold p
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 4*(k:ℝ) ≤ 3*r := by exact_mod_cast hk
    linarith
  have h : (16:ℝ)*16*p^30 ≤ 1/4 := by
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hu 30)
      (show 0 ≤ (16:ℝ)*16 by norm_num))
    norm_num
  calc
    _ = ((m.choose k:ℝ)*p^k) * ((r.choose k:ℝ)*p^k) * (p^30)^k := by
        change _ * (p^32)^k = _
        rw [show p^32 = p*p*p^30 by ring,mul_pow,mul_pow]
        ring
    _ ≤ 16^k * 16^k * (p^30)^k := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (choose_scaled hm hr) (choose_scaled (by omega) hr)
          (by positivity) (by positivity)
    _ ≤ _ := by
        rw [← mul_pow,← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h _

abbrev Choices (V W : Type) := V → Fin 32 → W

def intoSet (T : Finset W) : Finset (Fin 32 → W) :=
  Fintype.piFinset (fun _ => T)
theorem card_intoSet (T : Finset W) : (intoSet T).card = T.card^32 := by
  simp [intoSet,Fintype.card_piFinset]

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def event (S : Finset V) (T : Finset W) : Finset (Choices V W) :=
  Fintype.piFinset (fun v => if v ∈ S then intoSet T else univ)

omit [DecidableEq W] in
theorem event_card (S : Finset V) (T : Finset W) :
    (event S T).card = (T.card^32)^S.card *
      ((Fintype.card W)^32)^(Fintype.card V-S.card) := by
  rw [event,Fintype.card_piFinset]
  have h (v : V) : (if v ∈ S then intoSet T else univ).card =
      if v ∈ S then T.card^32 else (Fintype.card W)^32 := by
    split <;> simp [card_intoSet,Fintype.card_fun]
  simp only [h,prod_ite,prod_const,filter_mem_eq_inter,univ_inter]
  have hc : univ.filter (fun v => v ∉ S) = Sᶜ := by ext; simp
  rw [hc,card_compl]

def bad (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (k : ℕ) :=
  ((univ : Finset V).powersetCard k).biUnion fun S =>
    ((univ : Finset W).powersetCard k).biUnion fun T => event S T

theorem bad_card (k : ℕ) :
    (bad V W k).card ≤
      (Fintype.card V).choose k * (Fintype.card W).choose k *
      ((k^32)^k * ((Fintype.card W)^32)^(Fintype.card V-k)) := by
  unfold bad
  apply card_biUnion_le.trans
  have h (S : Finset V) (hs : S ∈ univ.powersetCard k) :
      (((univ : Finset W).powersetCard k).biUnion fun T => event S T).card ≤
      (Fintype.card W).choose k * ((k^32)^k * ((Fintype.card W)^32)^(Fintype.card V-k)) := by
    apply card_biUnion_le.trans
    have ht (T : Finset W) (ht : T ∈ univ.powersetCard k) : (event S T).card =
        (k^32)^k * ((Fintype.card W)^32)^(Fintype.card V-k) := by
      rw [event_card,(mem_powersetCard.mp hs).2,(mem_powersetCard.mp ht).2]
    rw [sum_congr rfl ht,sum_const,smul_eq_mul,card_powersetCard,card_univ]
  apply (sum_le_sum h).trans
  rw [sum_const,smul_eq_mul,card_powersetCard,card_univ,mul_assoc]

theorem bad_bound (hm : Fintype.card V ≤ 2*Fintype.card W) (hr : 0 < Fintype.card W)
    (hk : 4*k ≤ 3*Fintype.card W) (hle : k ≤ Fintype.card V) :
    ((bad V W k).card:ℝ) ≤ ((1:ℝ)/4)^k * Fintype.card (Choices V W) := by
  let m := Fintype.card V
  let r := Fintype.card W
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have h1 := Nat.cast_le (α:=ℝ) |>.mpr (bad_card (V:=V) (W:=W) k)
  apply h1.trans
  rw [show Fintype.card (Choices V W) = (r^32)^m by
    simp [Choices,Fintype.card_fun,r,m]]
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_right (union_estimate hm hr hk)
    (show (0:ℝ) ≤ ((r:ℝ)^32)^m by positivity))
  change _ ≤ _ * (((k:ℝ)/r)^32)^k * ((r:ℝ)^32)^m
  have he : ((r:ℝ)^32)^m = ((r:ℝ)^32)^k * ((r:ℝ)^32)^(m-k) := by
    rw [← pow_add,Nat.add_sub_of_le hle]
  rw [he,div_pow,div_pow]
  have hr2 : ((r:ℝ)^32)^k ≠ 0 := by positivity
  simp only [← mul_assoc,← mul_div_assoc,div_mul_cancel₀ _ hr2]
  exact le_rfl


theorem expansion (hm : Fintype.card V ≤ 2*Fintype.card W) (hr : 0 < Fintype.card W) :
    ∃ g : V → Finset W, (∀ v, (g v).card ≤ 32) ∧
    ∀ S : Finset V, 4*S.card ≤ 3*Fintype.card W → S.card ≤ (S.biUnion g).card := by
  let K := min (3*Fintype.card W / 4) (Fintype.card V)
  let B := (Ico 1 (K+1)).biUnion (bad V W)
  haveI : Nonempty W := Fintype.card_pos_iff.mp hr
  have hc : (B.card:ℝ) < Fintype.card (Choices V W) := by
    have hpos : (0:ℝ) < Fintype.card (Choices V W) := by exact_mod_cast Fintype.card_pos
    have he : (∑ k ∈ Ico 1 (K+1), ((1:ℝ)/4)^k) < 1 := by
      rw [sum_Ico_eq_sub _ (by omega)]
      simp only [sum_range_one,pow_zero]
      have hg := geom_sum_mul ((1:ℝ)/4) (K+1)
      linarith [show 0 ≤ ((1:ℝ)/4)^(K+1) by positivity]
    have hh : B.card ≤ ∑ k ∈ Ico 1 (K+1), (bad V W k).card := card_biUnion_le
    apply lt_of_le_of_lt (Nat.cast_le (α:=ℝ) |>.mpr hh)
    rw [Nat.cast_sum]
    apply lt_of_le_of_lt _ (mul_lt_of_lt_one_left hpos he)
    rw [sum_mul]
    apply sum_le_sum
    intro k hk
    have hk' := (mem_Ico.mp hk).2
    unfold K at hk'
    exact bad_bound hm hr (by omega) (by omega)
  have hne : ∃ f : Choices V W, f ∉ B := by
    by_contra! hn
    have hu : univ ⊆ B := fun f _ => hn f
    have hle := card_le_card hu
    rw [card_univ] at hle
    exact (not_lt_of_ge ((Nat.cast_le (α:=ℝ)).mpr hle)) hc
  obtain ⟨f,hf⟩ := hne
  let g := fun v => univ.image (f v)
  refine ⟨g,fun v => card_image_le.trans (by simp),?_⟩
  intro S hs
  by_contra! hlt
  have hk : S.card ∈ Ico 1 (K+1) := by
    have := card_le_univ S
    rw [mem_Ico]
    unfold K
    omega
  obtain ⟨T,hsub,htu,ht⟩ := exists_subsuperset_card_eq (subset_univ (S.biUnion g)) hlt.le
    (show S.card ≤ (univ : Finset W).card by rw [card_univ];omega)
  apply hf
  apply mem_biUnion.mpr
  refine ⟨S.card,hk,mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,?_⟩⟩
  refine mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨htu,ht⟩,?_⟩
  apply Fintype.mem_piFinset.mpr
  intro v
  by_cases hv : v ∈ S
  · rw [if_pos hv]
    apply Fintype.mem_piFinset.mpr
    intro j
    exact hsub (mem_biUnion.mpr ⟨v,hv,mem_image_of_mem _ (mem_univ j)⟩)
  rw [if_neg hv]
  exact mem_univ _

end RandomTree.Reserve
