import Graceful.BoxDuo

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
open Prune.Periodic
variable {D T H h R M i : ℕ}

def plain (m D T : ℕ) := (range (m+1)).filter fun i => T ≤ 2*(D*i) ∧ 2*(D*i)+4*D+T ≤ 2*m

theorem plain_mem (hd : 0 < D) :
    i ∈ plain m D T ↔ T ≤ 2*(D*i) ∧ 2*(D*i)+4*D+T ≤ 2*m := by
  have hh := Nat.le_mul_of_pos_left i hd
  simp only [plain,mem_filter,mem_range];omega

theorem plain_size (hd : 0 < D) :
    D*(plain m D T).card ≤ m ∧ m ≤ D*(plain m D T).card+2*T+5*D := by
  have hU : plain m D T ⊆ range (m/D) := by
    intro i hi
    have hh := (plain_mem hd).mp hi
    rw [mem_range,← Nat.succ_le_iff,Nat.le_div_iff_mul_le hd,Nat.mul_comm,Nat.mul_succ];omega
  have hu := Nat.mul_le_mul_left D (card_le_card hU)
  rw [card_range] at hu
  refine ⟨hu.trans (Nat.mul_div_le _ _),?_⟩
  let a := T/D+1
  let b := m/D
  have h₁ : T ≤ D*a ∧ D*a ≤ T+D := by
    unfold a
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_add_div T D
    have := Nat.mod_lt T hd
    omega
  have h₂ : D*b ≤ m ∧ m ≤ D*b + D := by
    unfold b
    have := Nat.mod_add_div m D
    have := Nat.mod_lt m hd
    omega
  have hs : Ico a (b-a-2) ⊆ plain m D T := by
    intro i hi
    rw [mem_Ico] at hi
    have hL := Nat.mul_le_mul_left D hi.1
    have hR := Nat.mul_le_mul_left D (show i+a+2 ≤ b by omega)
    simp only [Nat.mul_add] at hR
    rw [plain_mem hd];omega
  have hC := card_le_card hs
  rw [Nat.card_Ico] at hC
  have hv := Nat.mul_le_mul_left D (show b ≤ (plain m D T).card+a+a+2 by omega)
  simp only [Nat.mul_add] at hv
  omega

def forestLaw (m D i : ℕ) (hd : 0 < D) (s : Bool) :=
  uniformOff m s (D*i) (range (if s then 2*D else D))
    (nonempty_range_iff.mpr (by cases s <;> simp <;> omega))

theorem forest_support (hd : 0 < D) (hi : i ∈ plain m D T) {s : Bool} {x : V m}
    (hx : (forestLaw m D i hd s).mass x ≠ 0) :
    ∃ a < (if s then 2*D else D), x = place m s (D*i+a) ∧ D*i+a ≤ m ∧
      T ≤ 2*x.val ∧ T ≤ 2*(m-x.val) := by
  have hh := (plain_mem hd).mp hi
  obtain ⟨a,ha,rfl⟩ := support hx
  rw [mem_range] at ha
  refine ⟨a,ha,rfl,?_⟩
  cases s <;> simp [place,lab] at ha ⊢ <;> omega

theorem forest_atom (hd : 0 < D) (hi : i ∈ plain m D T) (s : Bool) (x : V m) :
    (forestLaw m D i hd s).mass x ≤ 1/(D:ℝ) := by
  have hh := (plain_mem hd).mp hi
  unfold forestLaw
  rw [off_range _ _ (by split <;> omega) (by split <;> omega)]
  apply (div_le_div_of_nonneg_right (mark_le _) (by positivity)).trans
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show D ≤ if s then 2*D else D by split <;> omega))

theorem forest_label (hd : 0 < D) (s : Bool) (x : V m) (T : ℕ) :
    ∑ i : ↥(plain m D T), (forestLaw m D i.val hd s).mass x ≤ 1/(D:ℝ) := by
  cases s
  · simpa only [forestLaw,Bool.false_eq_true,if_false,one_mul] using
      range_off_sum false x (plain m D T) hd (by decide : 0 < 1) (fun i hi => by
        have := (plain_mem hd).mp hi;omega)
  exact range_off_sum true x _ hd (by decide : 0 < 2) (fun i hi => by
    have := (plain_mem hd).mp hi;omega)

theorem forest_dist (hd : 0 < D) (hi : i ∈ plain m D T)
    {x y : V m} (hx : (forestLaw m D i hd false).mass x ≠ 0)
    (hy : (forestLaw m D i hd true).mass y ≠ 0) :
    T ≤ m-distLabel x y := by
  obtain ⟨a,ha,rfl,ha',_⟩ := forest_support hd hi hx
  obtain ⟨b,hb,rfl,hb',_⟩ := forest_support hd hi hy
  have hh := apart_length false ha' hb'
  rw [Bool.not_false] at hh
  rw [hh]
  have := (plain_mem hd).mp hi
  simp only [Bool.false_eq_true,↓reduceIte] at ha hb
  omega

def forestD (m D T d : ℕ) (hd : 0 < D) :=
  ∑ i ∈ plain m D T, duo (forestLaw m D i hd false) (forestLaw m D i hd true) d

theorem forest_formula (hd : 0 < D) (hi : i ∈ plain m D T) (hd' : d ≤ m) :
    duo (forestLaw m D i hd false) (forestLaw m D i hd true) d =
      strip (range D) (2*D) 1 (m-d) i + if d = 0 then 0 else strip (range D) (2*D) 1 (m+d) i := by
  have hh := (plain_mem hd).mp hi
  simpa only [forestLaw,Bool.false_eq_true,if_false,if_true,one_mul,Bool.not_false] using
    duo_formula (l:=1) (w:=2*D) (i:=i) (b:=D*i) (c:=D*i) false (nonempty_range_iff.mpr hd.ne')
      (by omega) (by intro a ha;rw [mem_range] at ha;omega) (by omega) (by ring) hd'

end RandomTree.Supply.Box
