import Graceful.Quantitative

/-! Transfer from the integer marginal inequalities (4) to the nominal
deficits before the draws. We sum the three roles on their full domains
before restricting to an adaptively selected subset. -/
noncomputable section
namespace RandomTree.Placement
open Finset Function Slot Fractional Colour
open scoped Classical
variable {N : ℕ} {U V : Finset (Slot N)} {m q ε b : ℝ} {W : Triple N → ℝ}
    {hq : 0 < q} {hp : 3*q ≤ 1}

theorem summed_div {α : Type} (S : Finset α) (f : α → ℝ) (x : ℝ) :
    (∑ i ∈ S, f i) / x = ∑ i ∈ S, f i / x := by simp only [div_eq_mul_inv,sum_mul]

def mult : Slot N → ℝ
  | parent _ => 1
  | _ => 2

theorem mult_pos (i : Slot N) : 1 ≤ mult i := by cases i <;> norm_num [mult]

def adjusted (q b : ℝ) (W : Triple N → ℝ) (z : Triple N) :=
  W z / ((2*q)^4*b)

theorem nominal_eq (hq : 0 < q) (hp : 3*q ≤ 1) (hb : 0 < b)
    (W : Triple N → ℝ) (i : Slot N) :
    nominalLoad (law q hq hp) (adjusted q b W) i = raw W i/(mult i*b) := by
  have he : raw (adjusted q b W) i = raw W i / ((2*q)^4*b) := by
    unfold raw
    rw [summed_div]
    apply sum_congr rfl
    intro z _
    split
    · unfold adjusted
      ring
    rw [zero_div]
  have ht : (law q hq hp).mass (tint i) = mult i*q := by
    cases i <;> simp [law,tint,mult]
  have hc : (∏ r, (law q hq hp).mass (colour r)) = q*(2*q)^4 := by
    simp [Role,Fin.prod_univ_succ,law,colour]
  have hi := (zero_lt_one.trans_le (mult_pos i))
  rw [nominalLoad,he,ht,hc]
  field_simp
  ring

theorem raw_total (hw : ∀ z, W z ≠ 0 → Injective (index z) ∧ slots z ⊆ V) :
    ∑ i ∈ V, raw W i / mult i = 3 * ∑ z, W z := by
  unfold raw
  simp only [summed_div]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases hz : W z = 0
  · simp [hz]
  obtain ⟨hj,hs⟩ := hw z hz
  have hrole (r : Role) : entry z r ∈ V := hs (mem_image_of_mem _ (mem_univ _))
  simp only [if_pos hj,mul_sum,summed_div]
  rw [sum_comm]
  have he (r : Role) :
      ∑ i ∈ V, W z * (if entry z r = i then (1:ℝ) else 0) / mult i =
        W z / mult (entry z r) := by
    rw [sum_eq_single_of_mem (entry z r) (hrole r)]
    · simp
    intro i _ hi
    simp [Ne.symm hi]
  simp only [he]
  simp [Role,Fin.sum_univ_succ,entry,mult]
  ring

theorem nominal_total (hq : 0 < q) (hp : 3*q ≤ 1) (hb : 0 < b)
    (hw : ∀ z, W z ≠ 0 → Injective (index z) ∧ slots z ⊆ V) :
    ∑ i ∈ V, nominalLoad (law q hq hp) (adjusted q b W) i = 3 * (∑ z, W z) / b := by
  simp only [nominal_eq hq hp hb,div_mul_eq_div_div]
  rw [← summed_div,raw_total hw]


def base (ε : ℝ) := 1+ε/2
def scaleW (ε : ℝ) := base ε+200*ε^2

structure Marginals (V : Finset (Slot N)) (W : Triple N → ℝ) (m ε : ℝ) : Prop where
  hm : 0 < m
  he : 0 < ε
  tiny : ε ≤ 1/100
  size : (V.card:ℝ) ≤ 3*m
  support : ∀ z, W z ≠ 0 → Injective (index z) ∧ slots z ⊆ V
  nn : ∀ z, 0 ≤ W z
  mass : m*(base ε-100*ε^2) ≤ ∑ z, W z
  loads : ∀ i ∈ V, raw W i ≤ mult i*base ε + 100*ε^2

variable (h : Marginals V W m ε)
include h
theorem Marginals.scale : 1 ≤ scaleW ε ∧ scaleW ε ≤ 2 := by
  unfold scaleW base
  constructor
  · nlinarith [h.he]
  nlinarith [h.he,h.tiny]

theorem Marginals.upper (hq : 0 < q) (hp : 3*q ≤ 1) (i : Slot N) (hi : i ∈ V) :
    nominalLoad (law q hq hp) (adjusted q (scaleW ε) W) i ≤ 1-50*ε^2 := by
  have hb := zero_lt_one.trans_le h.scale.1
  have hm := zero_lt_one.trans_le (mult_pos i)
  rw [nominal_eq hq hp hb,div_le_iff₀ (by positivity)]
  have hx := mul_le_mul_of_nonneg_left h.scale.2 (show 0 ≤ mult i*ε^2 by positivity)
  have hy := mul_le_mul_of_nonneg_right (mult_pos i) (sq_nonneg ε)
  have hu := h.loads i hi
  unfold scaleW at hx ⊢
  linarith only [hx,hy,hu]

theorem Marginals.rare (hq : 0 < q) (hp : 3*q ≤ 1) (i : Slot N) (hi : mult i = 2)
    (hl : 2*base ε-100*ε^2 ≤ raw W i) :
    1-nominalLoad (law q hq hp) (adjusted q (scaleW ε) W) i ≤ 250*ε^2 := by
  have hb := zero_lt_one.trans_le h.scale.1
  rw [nominal_eq hq hp hb,hi,sub_le_comm,le_div_iff₀ (by positivity)]
  have hx := mul_le_mul_of_nonneg_right h.scale.1 (sq_nonneg ε)
  unfold scaleW at hx ⊢
  linarith only [hx,hl]

theorem Marginals.deficit (hq : 0 < q) (hp : 3*q ≤ 1) (hu : U ⊆ V) :
    ∑ i : ↥U, (1-nominalLoad (law q hq hp) (adjusted q (scaleW ε) W) i.val) ≤
      900*ε^2*m := by
  let l := nominalLoad (law q hq hp) (adjusted q (scaleW ε) W)
  have hb := zero_lt_one.trans_le h.scale.1
  have hm := h.hm
  have hnn : ∀ i ∈ V, 0 ≤ 1-l i := by
    intro i hi
    exact sub_nonneg.mpr ((h.upper hq hp i hi).trans (sub_le_self _ (by positivity)))
  have hs := sum_le_sum_of_subset_of_nonneg (f:=fun i => 1-l i) hu (fun i hi _ => hnn i hi)
  rw [← sum_coe_sort] at hs
  refine hs.trans ?_
  unfold l
  rw [sum_sub_distrib,nominal_total hq hp hb h.support,sum_const,nsmul_eq_mul,mul_one,
    sub_le_comm,le_div_iff₀ hb]
  have h1 := mul_le_mul_of_nonneg_right h.scale.1 (show 0 ≤ ε^2*m by positivity)
  have h2 := mul_le_mul_of_nonneg_right h.size hb.le
  unfold scaleW at h1 h2 ⊢
  linarith only [h1,h2,h.mass]

theorem Marginals.uniform (hq : 0 < q) (hp : 3*q ≤ 1) (z : Triple N)
    (hz : ε*m/(2*(m+1)^3) ≤ W z) (hm : 1 ≤ m) :
    ε/(32*m^2) ≤ adjusted q (scaleW ε) W z := by
  have hm' := h.hm
  have hb := zero_lt_one.trans_le h.scale.1
  have he := h.he
  have ht := pow_le_one₀ (by positivity : 0 ≤ 2*q) (by linarith : 2*q ≤ 1) (n:=4)
  have hu : (2*q)^4 * scaleW ε ≤ 2 :=
    (mul_le_of_le_one_left hb.le ht).trans h.scale.2
  unfold adjusted
  refine le_trans ?_ (div_le_div₀ (h.nn z) hz (by positivity) hu)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),div_mul_eq_mul_div,div_le_div_iff₀
    (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ m+1) (by linarith : m+1 ≤ 2*m) 3) he.le]

end RandomTree.Placement
