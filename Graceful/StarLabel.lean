import Graceful.StarGrid

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
open Prune.Periodic
variable {D T H h R M i : ℕ}
variable {P side : Bool} {x : V m}


def ends (x : V m) := min x.val (m-x.val)
theorem ends_eq (x : V m) (side : Bool) (ht : 2*offsetAt side x ≤ m) :
    ends x = offsetAt side x := by cases side <;> simp [ends,offsetAt] at * <;> omega

theorem center_atom (hD : Width D) (hi : i ∈ grid D h j T) (hT : 10*T ≤ m)
    (P side : Bool) (x : V m) :
    (centerLaw m D h i hD P side).mass x ≤
      (if 3*h+100 < 4*ends x then (1:ℝ) else 3)/D := by
  have hh := (grid_mem hD).mp hi
  have hh' := hD.big
  by_cases hy : (centerLaw m D h i hD P side).mass x = 0
  · rw [hy];split <;> positivity
  obtain ⟨hl,hu,_,hx⟩ := center_bounds hi hT hy
  have hp := pad_le P side
  rw [ends_eq x side (by omega)]
  unfold centerLaw
  rw [off_value _ _ _ (by intro a ha;have := center_slot ha;omega)]
  apply (div_le_div_of_nonneg_right (mark_le _) (by positivity)).trans
  rw [hD.count]
  split_ifs <;> first | omega | exact le_rfl | skip
  all_goals
    have := hD.full
    have hd : (0:ℝ) < D := by exact_mod_cast hD.pos
    have he : (0:ℝ) < (↑(D/3:ℕ):ℝ) := by exact_mod_cast (show 0 < D/3 by omega)
    rw [div_le_div_iff₀ (by positivity) hd]
    have h3 : (D:ℝ) = 3*(↑(D/3:ℕ):ℝ) := by exact_mod_cast (show D=3*(D/3) by omega)
    linarith

theorem leaf_atom (hD : Width D) (hi : i ∈ grid D h j T) (hT : 10*T ≤ m)
    (side : Bool) (x : V m) :
    (leafLaw m D i hD side).mass x ≤ 1/(D:ℝ) := by
  have hg := (grid_mem hD).mp hi
  have hd := hD.big
  unfold leafLaw
  rw [off_range _ _ (by omega) (by rw [mul_assoc];omega)]
  exact (div_le_div_of_nonneg_right (mark_le _) (by positivity)).trans
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show D ≤ 4*(3*D) by omega)))

abbrev StarIx (D h j T : ℕ) := Bool × ↥(grid D h j T)

def starL (D h j T : ℕ) (hD : Width D) (P : Bool) (p : Law Hue) (x : V m) :=
  ∑ l : StarIx D h j T, factorAt p j (4*(D*l.2.val)) *
    ((centerLaw m D h l.2.val hD P l.1).mass x + 8*(leafLaw m D l.2.val hD l.1).mass x)

theorem starL_zero (hD : Width D) (hT : 10*T ≤ m) (hx : T ≤ ends x) :
    starL D h j T hD P p x = 0 := by
  apply sum_eq_zero
  intro l _
  have ha : (centerLaw m D h l.2.val hD P l.1).mass x = 0 := by
    by_contra hn
    have hu := (center_bounds l.2.property hT hn).2.2.2
    rw [ends_eq x l.1 (by omega)] at hx
    have := (grid_mem hD).mp l.2.property
    have := hD.big;omega
  have hb : (leafLaw m D l.2.val hD l.1).mass x = 0 := by
    by_contra hn
    have hu := (leaf_bounds l.2.property hT hn).2.2.2
    rw [ends_eq x (!l.1) (by omega)] at hx;omega
  rw [ha,hb,mul_zero,add_zero,mul_zero]

theorem center_total (hD : Width D) (hT : 10*T ≤ m) (P : Bool) (x : V m) (j h) :
    ∑ l : StarIx D h j T, (centerLaw m D h l.2.val hD P l.1).mass x ≤
      (if 3*h+100 < 4*ends x then (1:ℝ) else 3)/D := by
  let f (l : StarIx D h j T) := (centerLaw m D h l.2.val hD P l.1).mass x
  by_cases ht : ∃ l, f l ≠ 0
  · obtain ⟨l,hl⟩ := ht
    change ∑ i, f i ≤ _
    rw [sum_eq_single_of_mem l (mem_univ _)]
    · exact center_atom hD l.2.property hT P l.1 x
    intro u _ hne
    by_contra hn
    apply hne
    obtain ⟨a,b,_,c⟩ := center_bounds (hD:=hD) (P:=P) (side:=l.1) (x:=x) l.2.property hT hl
    obtain ⟨a',b',_,c'⟩ := center_bounds (hD:=hD) (P:=P) (side:=u.1) (x:=x) u.2.property hT hn
    have hv := (grid_mem hD).mp l.2.property
    have := hD.big
    have he : u.1 = l.1 := by
      by_contra hh
      cases hu : u.1 <;> cases hl' : l.1 <;> simp [hu,hl',offsetAt] at c c' hh <;> omega
    rw [he] at a' b'
    refine Prod.ext he (Subtype.ext (le_antisymm ?_ ?_))
    · by_contra! hh;have hh' := Nat.mul_le_mul_left D (Nat.succ_le_of_lt hh)
      rw [Nat.mul_succ] at hh';omega
    by_contra! hh;have hh' := Nat.mul_le_mul_left D (Nat.succ_le_of_lt hh)
    rw [Nat.mul_succ] at hh';omega
  push_neg at ht
  change ∑ i, f i ≤ _
  rw [sum_eq_zero (fun l _ => ht l)]
  split <;> positivity

theorem leaf_total (hD : Width D) (hT : 10*T ≤ m) (x : V m) (j h) :
    ∑ l : StarIx D h j T, (leafLaw m D l.2.val hD l.1).mass x ≤
      (if 3*h+100 < 4*ends x then 1/(↑(3*D:ℕ):ℝ) else 0) := by
  have hd := hD.big
  have ha (s : Bool) : ∑ i : ↥(grid D h j T), (leafLaw m D i.val hD s).mass x ≤
      1/(↑(3*D:ℕ):ℝ) :=
    range_off_sum (!s) _ _ (by omega) (by decide : 0 < 4) (fun i hi => by
      have := (grid_mem hD).mp hi;rw [mul_assoc];omega)
  have hz (s : Bool) (hs : T ≤ offsetAt (!s) x ∨ ¬3*h+100 < 4*ends x) :
      ∑ i : ↥(grid D h j T), (leafLaw m D i.val hD s).mass x = 0 := by
    apply sum_eq_zero
    intro i _
    by_contra hn
    have hh := leaf_bounds i.property hT hn
    rw [ends_eq x (!s) (by omega)] at hs
    omega
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  split
  · by_cases he : T ≤ offsetAt (!true) x
    · rw [hz true (.inl he),zero_add];exact ha false
    have hv : T ≤ offsetAt (!false) x := by simp [offsetAt] at he ⊢;omega
    rw [hz false (.inl hv),add_zero];exact ha true
  next he => rw [hz true (.inr he),hz false (.inr he),add_zero]

theorem starL_cap (hD : Width D) (hT : 10*T ≤ m) (x : V m) :
    D/4 * starL D h j T hD P p x ≤ (11:ℝ)/12 := by
  have hh := add_le_add (center_total hD hT P x j h)
    (mul_le_mul_of_nonneg_left (leaf_total hD hT x j h) (show (0:ℝ) ≤ 8 by norm_num))
  rw [mul_sum,← sum_add_distrib] at hh
  have hg := sum_le_sum (s:=univ) (fun l (_ : l ∈ (univ : Finset (StarIx D h j T))) =>
    mul_le_of_le_one_left (add_nonneg ((centerLaw m D h l.2.val hD P l.1).pos x)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) ((leafLaw m D l.2.val hD l.1).pos x)))
      (factor_range p j (4*(D*l.2.val))).2)
  refine le_trans (mul_le_mul_of_nonneg_left (hg.trans hh) (by positivity : 0 ≤ (D:ℝ)/4)) ?_
  have hd := hD.pos
  have hp : (0:ℝ) < D := by exact_mod_cast hd
  split <;> push_cast <;> field_simp <;> rw [div_le_iff₀ (by positivity)] <;> linarith

end RandomTree.Supply.Box
