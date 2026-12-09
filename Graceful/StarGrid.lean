import Graceful.StarOffsets

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
open Prune.Periodic
variable {D T H h R M i : ℕ}
variable {P side : Bool} {x : V m}


theorem across (s : Bool) {x y : V m}
    (h : offsetAt s x + offsetAt (!s) y ≤ m) :
    m-distLabel x y = offsetAt s x + offsetAt (!s) y := by
  cases s <;> simp [offsetAt,distLabel] at * <;> omega

theorem star_dist {hD : Width D} (hi : i ∈ grid D h j T) (hT : 10*T ≤ m)
    {x y : V m} (hx : (centerLaw m D h i hD P side).mass x ≠ 0)
    (hy : (leafLaw m D i hD side).mass y ≠ 0) :
    4*(D*i) ≤ m-distLabel x y ∧ m-distLabel x y < 4*(D*i)+16*D := by
  obtain ⟨ha,hb,_,hc⟩ := center_bounds hi hT hx
  obtain ⟨ha',hb',_,hc'⟩ := leaf_bounds hi hT hy
  have := hD.big
  have := pad_le P side
  rw [across side (by omega)];omega

def factorAt (p : Law Hue) (j k : ℕ) : ℝ := if k < j then 1 else Split.cap p

theorem factor_range (p : Law Hue) (j k) : factorAt p j k ∈ Set.Icc (0:ℝ) 1 := by
  have := p.pos 0
  have := p.pos 1
  have := p.pos 2
  unfold factorAt
  split
  · exact ⟨by norm_num,le_rfl⟩
  exact ⟨add_nonneg (p.pos _) (p.pos _),by rw [Split.cap_eq];linarith⟩

theorem factor_eq {d : ℕ} (p : Law Hue) (hj : j ≤ m) (hd : d ≤ m) :
    Split.capacity p m j d = factorAt p j (m-d) := by
  unfold Split.capacity factorAt
  split_ifs <;> first | rfl | omega

def starD (m D h j T d : ℕ) (hD : Width D) (P side : Bool) (p : Law Hue) :=
  ∑ i ∈ grid D h j T, factorAt p j (4*(D*i)) *
    duo (centerLaw m D h i hD P side) (leafLaw m D i hD side) d

theorem star_formula (hD : Width D) (hi : i ∈ grid D h j T) (hT : 10*T ≤ m)
    (hd : d ≤ m) (P side : Bool) (p : Law Hue) :
    factorAt p j (4*(D*i)) * duo (centerLaw m D h i hD P side) (leafLaw m D i hD side) d =
      factorAt p j (m-d) * strip (centers D P side (m-d < 3*h)) (4*D) 3 (m-d) i := by
  have h₁ := (grid_mem hD).mp hi
  have hb := hD.big
  have hc := pad_le P side
  have bound {low} (a) (ha : a ∈ centers D P side low) : a < D+3 := by
    have := center_slot ha;omega
  have shift : 4*(3*D) = 3*(4*D) := by omega
  have ee : leafLaw m D i hD side =
      uniformOff m (!side) (3*D*i) (range (3*(4*D))) (nonempty_range_iff.mpr (by omega)) := by
    unfold leafLaw;congr 1;rw [shift]
  rw [ee,centerLaw,duo_formula (w:=4*D) (l:=3) (i:=i) _ _ (by omega)
    (by intro a ha;have := bound _ ha;omega) (by rw [mul_assoc];omega) (by ring) hd]
  have zero {low : Prop} (z) (hz : z < 4*(D*i) ∨ 4*(D*i)+16*D ≤ z) :
      strip (centers D P side low) (4*D) 3 z i = 0 := by
    unfold strip avgOff
    have he (a) (ha : a ∈ centers D P side low) : ¬coversAt (4*D) 3 a z i := by
      have := bound _ ha
      unfold coversAt;rw [mul_assoc];omega
    rw [sum_eq_zero (fun a ha => no (he a ha)),zero_div,zero_div]
  rw [zero (m+d) (by omega),ite_self,add_zero]
  by_cases hz : m-d < 4*(D*i) ∨ 4*(D*i)+16*D ≤ m-d
  · rw [zero _ hz,zero _ hz,mul_zero,mul_zero]
  rw [show (4*(D*i) < 3*h) = (m-d < 3*h) from propext (by omega)]
  unfold factorAt
  split_ifs <;> first | rfl | omega

theorem star_sum (hD : Width D) (hT : 10*T ≤ m) (hd : d ≤ m) (P side : Bool) (p : Law Hue) :
    starD m D h j T d hD P side p = factorAt p j (m-d) *
      ∑ i ∈ grid D h j T, strip (centers D P side (m-d < 3*h)) (4*D) 3 (m-d) i := by
  rw [starD,mul_sum]
  exact sum_congr rfl fun i hi => star_formula hD hi hT hd P side p

theorem star_cap (hD : Width D) (hT : 10*T ≤ m) (hd : d ≤ m) (P side : Bool) (p : Law Hue) :
    starD m D h j T d hD P side p ≤ factorAt p j (m-d)*(1/(↑(4*D:ℕ):ℝ)) := by
  rw [star_sum hD hT hd]
  exact mul_le_mul_of_nonneg_left (strip_upper (hD.nonempty _ _ _) (by have := hD.pos;omega)
    (by decide) _ _) (factor_range _ _ _).1

theorem star_zero (hD : Width D) (hT : 10*T ≤ m) (hk : T ≤ m-d) (P side : Bool) (p : Law Hue) :
    starD m D h j T d hD P side p = 0 := by
  apply sum_eq_zero
  intro i hi
  apply mul_eq_zero_of_right
  apply duo_zero
  rintro x hx y hy rfl
  have := star_dist hi hT hx hy
  have := (grid_mem hD).mp hi
  omega

def clear (D h j T k : ℕ) :=
  h+40*D ≤ k ∧ k+20*D ≤ T ∧ (k+20*D ≤ j ∨ j+20*D ≤ k) ∧
    (k+20*D ≤ 3*h ∨ 3*h+40*D ≤ k)

theorem star_exact (hD : Width D) (hT : 10*T ≤ m) (hd : d ≤ m) (hk : clear D h j T (m-d))
    (P side : Bool) (p : Law Hue) :
    starD m D h j T d hD P side p = factorAt p j (m-d)*(1/(↑(4*D:ℕ):ℝ)) := by
  rw [star_sum hD hT hd]
  have hb := hD.big
  have hc := pad_le P side
  unfold clear at hk
  congr 1
  apply strip_exact (hD.nonempty _ _ _) (by omega) (by decide)
  · intro a ha;have := center_slot ha;omega
  intro a ha i hi
  have := center_slot ha
  unfold coversAt at hi
  rw [mul_assoc] at hi
  rw [grid_mem hD];omega

end RandomTree.Supply.Box
