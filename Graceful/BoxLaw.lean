import Graceful.LatticeWindows

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
open Prune.Periodic
variable {A : Finset ℕ} {b' c i w l h y : ℕ}

def place (m : ℕ) (side : Bool) (y : ℕ) : V m := lab m (if side then m-y else y)
theorem offset_place (s : Bool) (hy : y ≤ m) : offsetAt s (place m s y) = y := by
  cases s <;> simp [offsetAt,place,lab] <;> omega

theorem place_offset (s : Bool) (x : V m) : place m s (offsetAt s x) = x := by
  apply Fin.ext
  cases s <;> simp [offsetAt,place,lab] <;> omega

theorem offset_eq (s : Bool) (x : V m) (hy : y ≤ m) :
    place m s y = x ↔ offsetAt s x = y :=
  ⟨fun he => he ▸ offset_place s hy,fun he => he ▸ place_offset s x⟩

theorem apart_length (s : Bool) {x y : ℕ} (hx : x ≤ m) (hy : y ≤ m) :
    distLabel (place m s x) (place m (!s) y) = ((m:ℤ)-x-y).natAbs := by
  cases s <;> simp [distLabel,place,lab] <;> omega

def uniformOff (m : ℕ) (s : Bool) (b : ℕ) (A : Finset ℕ) (hA : A.Nonempty) : Law (V m) where
  mass x := avgOff A fun i => mark (place m s (b+i) = x)
  pos x := div_nonneg (sum_nonneg fun _ _ => mark_nn _) (by positivity)
  total := by
    simp only [avgOff,div_eq_mul_inv,← sum_mul]
    rw [sum_comm]
    have h (i) : ∑ x : V m, mark (place m s (b+i) = x) = 1 := by
      rw [sum_eq_single_of_mem (place m s (b+i)) (mem_univ _) (fun y _ hy => no (Ne.symm hy))]
      exact yes rfl
    simp only [h,sum_const,nsmul_eq_mul,mul_one]
    exact mul_inv_cancel₀ (by exact_mod_cast (card_pos.mpr hA).ne')

theorem off_mean (s : Bool) (b : ℕ) (hA : A.Nonempty) (f : V m → ℝ) :
    mean (uniformOff m s b A hA) f = avgOff A (fun i => f (place m s (b+i))) := by
  simp only [mean,uniformOff,avgOff,div_eq_mul_inv,mul_right_comm _ (A.card:ℝ)⁻¹,← sum_mul]
  simp only [sum_mul]
  rw [sum_comm]
  simp [mark,ite_mul]

theorem off_value (s : Bool) (b : ℕ) (hA : A.Nonempty) (hb : ∀ i ∈ A, b+i ≤ m) (x : V m) :
    (uniformOff m s b A hA).mass x = mark (∃ i ∈ A, offsetAt s x = b+i)/(A.card:ℝ) := by
  unfold uniformOff
  change avgOff A _ = _
  unfold avgOff
  congr 1
  by_cases hh : ∃ i ∈ A, offsetAt s x = b+i
  · rw [yes hh]
    obtain ⟨i,hi,he⟩ := hh
    rw [sum_eq_single_of_mem i hi,yes ((offset_eq s x (hb i hi)).mpr he)]
    exact fun v hv hv' => no fun he' => hv' (by have := (offset_eq s x (hb v hv)).mp he'; omega)
  rw [no hh]
  exact sum_eq_zero fun i hi => no fun he => hh ⟨i,hi,(offset_eq s x (hb i hi)).mp he⟩

theorem off_range (s : Bool) (b : ℕ) (hw : 0 < w) (hb : b+w ≤ m+1) (x : V m) :
    (uniformOff m s b (range w) (nonempty_range_iff.mpr hw.ne')).mass x =
    mark (b ≤ offsetAt s x ∧ offsetAt s x < b+w)/(w:ℝ) := by
  rw [off_value _ _ _ (by intro i hi;rw [mem_range] at hi;omega),card_range]
  have he : (∃ i ∈ range w, offsetAt s x = b+i) ↔ b ≤ offsetAt s x ∧ offsetAt s x < b+w := by
    simp only [mem_range]
    constructor
    · rintro ⟨i,hi,h⟩;omega
    intro h;exact ⟨offsetAt s x-b,by omega,by omega⟩
  rw [he]

theorem support {s : Bool} {hA : A.Nonempty} {x : V m}
    (h : (uniformOff m s b A hA).mass x ≠ 0) : ∃ i ∈ A, x = place m s (b+i) := by
  by_contra! he
  apply h
  change avgOff A _ = 0
  unfold avgOff
  rw [sum_eq_zero (fun i hi => no (Ne.symm (he i hi))),zero_div]

def duo (P Q : Law (V m)) (d : ℕ) :=
  mean P fun x => mean Q fun y => mark (distLabel x y = d)

theorem duo_comm (P Q : Law (V m)) (d) : duo P Q d = duo Q P d := by
  unfold duo
  rw [exchange]
  have hh (x y : V m) : distLabel x y = distLabel y x := by unfold distLabel;omega
  simp only [hh]

theorem edge_prob (P : V m → Law (V m)) {v y : V m} (h : v ≠ y) (d) :
    mean (product P) (fun f => mark (partialLength f s(v,y) = d)) = duo (P v) (P y) d := by
  change mean (product P) (fun f => mark (distLabel (f v) (f y) = d)) = _
  rw [← resample P v,← resample P y]
  simp only [update_self,update_of_ne (Ne.symm h),constant]
  unfold duo
  rw [exchange]

end RandomTree.Supply.Box
