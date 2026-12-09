import Graceful.BoxLaw

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}

variable {A : Finset ℕ} {b' c i w l h y : ℕ}

theorem avg_add (A : Finset ℕ) (f g : ℕ → ℝ) :
    avgOff A (fun i => f i + g i) = avgOff A f + avgOff A g := by
  simp only [avgOff,sum_add_distrib,add_div]

theorem avg_div (A : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) :
    avgOff A (fun i => f i / c) = avgOff A f / c := by
  simp only [avgOff,div_eq_mul_inv,← sum_mul]
  ring

theorem avg_congr (A : Finset ℕ) {f g : ℕ → ℝ} (h : ∀ i ∈ A, f i = g i) :
    avgOff A f = avgOff A g := congrArg (fun a : ℝ => a/A.card) (sum_congr rfl h)

theorem target_sum (a l x : ℕ) :
    ∑ u ∈ range l, mark (a+u = x) = mark (a ≤ x ∧ x < a+l) := by
  by_cases h : a ≤ x ∧ x < a+l
  · rw [yes h,sum_eq_single_of_mem (x-a) (mem_range.mpr (by omega))]
    · exact yes (by omega)
    exact fun y _ hy => no (by omega)
  rw [no h];exact sum_eq_zero fun i hi => no (by rw [mem_range] at hi;omega)

theorem duo_formula (s : Bool) (hA : A.Nonempty) (hw : 0 < l*w)
    (hb : ∀ a ∈ A, b+a ≤ m) (hc : c+l*w ≤ m+1) (he : b+c = w*i)
    (hd : d ≤ m) :
    duo (uniformOff m s b A hA) (uniformOff m (!s) c (range (l*w))
      (nonempty_range_iff.mpr hw.ne')) d =
      strip A w l (m-d) i + if d = 0 then 0 else strip A w l (m+d) i := by
  rw [duo,off_mean]
  have h (a) (ha : a ∈ A) :
      mean (uniformOff m (!s) c (range (l*w)) (nonempty_range_iff.mpr hw.ne'))
        (fun y => mark (distLabel (place m s (b+a)) y = d)) =
        mark (coversAt w l a (m-d) i)/((l*w:ℕ):ℝ) +
          if d = 0 then 0 else mark (coversAt w l a (m+d) i)/((l*w:ℕ):ℝ) := by
    rw [off_mean,avgOff,card_range]
    have h' (u) (hu : u ∈ range (l*w)) :
        mark (distLabel (place m s (b+a)) (place m (!s) (c+u)) = d) =
          mark (w*i+a+u = m-d) + if d = 0 then 0 else mark (w*i+a+u = m+d) := by
      rw [apart_length s (hb a ha) (by rw [mem_range] at hu;omega)]
      unfold mark
      split_ifs <;> norm_num <;> omega
    rw [sum_congr rfl h',sum_add_distrib,target_sum]
    by_cases h0 : d = 0
    · simp only [h0,if_true,sum_const_zero,add_zero];rfl
    simp only [if_neg h0,target_sum,add_div];rfl
  rw [avg_congr A h]
  by_cases h0 : d = 0
  · simp only [h0,if_true,add_zero,avg_div,strip]
  simp only [if_neg h0,avg_add,avg_div,strip]

theorem range_off_sum (s : Bool) (x : V m) (R : Finset ℕ) (hw : 0 < w) (hl : 0 < l)
    (h : ∀ i ∈ R, w*i+l*w ≤ m+1) :
    ∑ i : ↥R, (uniformOff m s (w*i.val) (range (l*w))
      (nonempty_range_iff.mpr (mul_pos hl hw).ne')).mass x ≤ 1/(w:ℝ) := by
  have eq (i : ↥R) : (uniformOff m s (w*i.val) (range (l*w))
      (nonempty_range_iff.mpr (mul_pos hl hw).ne')).mass x =
      mark (coversAt w l 0 (Prune.Periodic.offsetAt s x) i.val)/((l*w:ℕ):ℝ) := by
    rw [off_range _ _ (mul_pos hl hw) (h i i.property)]
    simp [coversAt]
  simp_rw [eq]
  rw [← attach_eq_univ, sum_attach R (fun i => mark (coversAt w l 0 (Prune.Periodic.offsetAt s x) i)/((l*w:ℕ):ℝ))]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  refine (div_le_div_of_nonneg_right (mult_upper hw R l 0 (Prune.Periodic.offsetAt s x))
    (by positivity : 0 ≤ ((l*w:ℕ):ℝ))).trans_eq ?_
  push_cast;field_simp

end RandomTree.Supply.Box
