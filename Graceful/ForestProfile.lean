import Graceful.ForestGrid

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
open Prune.Periodic
variable {D T H h R M i : ℕ}

theorem duo_zero {P Q : Law (V m)} (hu : ∀ x, P.mass x ≠ 0 → ∀ y, Q.mass y ≠ 0 →
    distLabel x y ≠ d) : duo P Q d = 0 := by
  unfold duo mean
  apply sum_eq_zero
  intro x _
  by_cases hx : P.mass x = 0
  · exact mul_eq_zero_of_left hx _
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro y _
  by_cases hy : Q.mass y = 0
  · exact mul_eq_zero_of_left hy _
  exact mul_eq_zero_of_right _ (no (hu x hx y hy))

theorem forest_zero (hd : 0 < D) (h : m-d < T) : forestD m D T d hd = 0 := by
  apply sum_eq_zero
  intro i hi
  apply duo_zero
  rintro x hx y hy rfl
  exact not_lt_of_ge (forest_dist hd hi hx hy) h

theorem forest_cap (hd : 0 < D) (hd' : d ≤ m) (T) : forestD m D T d hd ≤ 1/(D:ℝ) := by
  unfold forestD
  rw [sum_congr rfl (fun _ hi => forest_formula hd hi hd'),sum_add_distrib]
  have hh (x) := strip_upper (nonempty_range_iff.mpr hd.ne') (show 0 < 2*D by omega)
    (show 0 < 1 by omega) (plain m D T) x
  have he : (1:ℝ)/(↑(2*D:ℕ)) + 1/(↑(2*D:ℕ)) = 1/(D:ℝ) := by push_cast;ring
  refine le_trans (add_le_add (hh _) ?_) he.le
  by_cases h0 : d = 0
  · simp only [if_pos h0,sum_const_zero];positivity
  simpa only [if_neg h0] using hh (m+d)

theorem forest_exact (hd : 0 < D) (hd' : 0 < d) (hk : T+5*D ≤ m-d) :
    forestD m D T d hd = 1/(D:ℝ) := by
  have hv : d ≤ m := by omega
  unfold forestD
  rw [sum_congr rfl (fun _ hi => forest_formula hd hi hv),sum_add_distrib]
  simp only [if_neg hd'.ne']
  have exact' (x) (hx : T+5*D ≤ x) (hx' : x+T+4*D ≤ 2*m) :
      ∑ i ∈ plain m D T, strip (range D) (2*D) 1 x i = 1/(↑(2*D:ℕ):ℝ) := by
    apply strip_exact (nonempty_range_iff.mpr hd.ne') (by omega) (by omega)
    · intro u hu;rw [mem_range] at hu;omega
    intro u hu i hi
    rw [mem_range] at hu
    rw [plain_mem hd]
    unfold coversAt at hi
    rw [mul_assoc 2 D i] at hi
    omega
  rw [exact' (m-d) hk (by omega),exact' (m+d) (by omega) (by omega)]
  push_cast;ring

theorem bipartition {G : SimpleGraph (V m)} (ht : G.IsTree) (z : V m) :
    ∃ col : V m → Bool, ∀ x y, G.Adj x y → col x ≠ col y := by
  obtain ⟨R⟩ := rooted ht z
  have step (x y : V m) (h : G.Adj x y) : rank G z x ≤ rank G z y + 1 := by
    have h' : rank G z y ∈ Set.range (SimpleGraph.Walk.length : G.Walk y z → ℕ) :=
      Nat.sInf_mem (Set.range_nonempty_iff_nonempty.mpr (ht.1 y z))
    obtain ⟨w,hw⟩ := h'
    rw [← hw]
    exact Nat.sInf_le ⟨SimpleGraph.Walk.cons h w,rfl⟩
  have odd (x y : V m) (h : G.Adj x y) (he : R.p x = y) : rank G z x = rank G z y + 1 := by
    have hx : x ≠ z := by rintro rfl;exact h.ne (R.top.symm.trans he)
    have hh := R.decrease x hx
    rw [he] at hh
    exact le_antisymm (step x y h) hh
  refine ⟨fun v => decide (rank G z v % 2 = 0),fun x y h => ?_⟩
  simp only [ne_eq,decide_eq_decide]
  rcases R.all h with he|he
  · have := odd x y h he;omega
  have := odd y x h.symm he;omega

end RandomTree.Supply.Box
