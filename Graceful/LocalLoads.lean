import Graceful.Palette

/-! Local estimates on the actual path matrix, uniform in later edits. -/
noncomputable section
namespace RandomTree.Placement
open Finset Function Slot Fractional Colour Real
open scoped Classical
variable {N : ℕ} {U : Finset (Slot N)} {y x : Draw N → Hue} {hn : 0 < N}
  {w : Triple N → ℝ} {B ε : ℝ}

theorem query_load (h : encodes hn U y) (w : Triple N → ℝ) (i : ↥U) :
    observed w y (query hn i.val) =
      loads (matrix (block U)) (fun e => w e.val) i := by
  have he : (univ.filter (fun z => Injective (index z) ∧ accepted y z)) = paths U := by
    ext z
    simp [paths_iff h]
  unfold observed
  rw [← sum_filter,he,← sum_coe_sort,load_eq]
  exact sum_congr rfl fun z _ => by rw [query_sum h i z]

def raw (w : Triple N → ℝ) (i : Slot N) : ℝ :=
  ∑ z, if Injective (index z) then w z * ∑ r, (if entry z r = i then (1:ℝ) else 0) else 0

theorem query_forecast (hn : 0 < N) (p : Law Hue) (w : Triple N → ℝ)
    {i : Slot N} (hi : inRange i) :
    p.mass (tint i) * predicted p w (query hn i) =
      (∏ r, p.mass (colour r)) * raw w i := by
  unfold predicted raw
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro z _
  split
  · rw [mul_left_comm,mul_left_comm (∏ r, p.mass (colour r))]
    congr 1
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro r _
    rw [query_entry hi]
    by_cases he : entry z r = i
    · rw [if_pos he,one_mul,mul_one,← he,entry_tint]
      exact mul_prod_erase _ (fun s => p.mass (colour s)) (mem_univ r)
    rw [if_neg he,zero_mul,mul_zero,mul_zero]
  rw [mul_zero,mul_zero]

def LocalLoads (p : Law Hue) (w : Triple N → ℝ) (η : ℝ) (x : Draw N → Hue) :=
  ∀ (hn : 0 < N) (U : Finset (Slot N)) (y : Draw N → Hue), encodes hn U y →
    ∀ (D : Finset (Draw N)), (∀ j ∉ D, x j = y j) →
    ∀ i : ↥U, ∀ d : ℝ, 0 ≤ d →
    (∀ r, ∑ j ∈ D, exposure (trials w (r,draw hn i.val)) j ≤ d) →
    |loads (matrix (block U)) (fun e => w e.val) i -
      (∏ r, p.mass (colour r)) * raw w i.val / p.mass (tint i.val)| ≤ 5*(η+d)

theorem local_of_transfer {p : Law Hue} (hp : ∀ c, 0 < p.mass c)
    {η : ℝ} (hη : 0 ≤ η)
    (h : UniformTransfer (fun _ => p) (trials w) (fun _ => η) x) : LocalLoads p w η x := by
  intro hn U y hy D he i d hd hs
  have ht := h D y he (query hn i.val)
  rw [observed_sum _ _ (query_supported hy i),query_load hy,predicted_sum] at ht
  rw [← query_forecast hn p w ((hy _).mp i.property).1,
    mul_div_cancel_left₀ _ (hp _).ne']
  apply ht.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (query_total hn i.val) (add_nonneg hη hd))
  rw [sum_mul]
  apply sum_le_sum
  rintro ⟨r,j⟩ _
  by_cases hh : j = draw hn i.val
  · subst j
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hs r)) (abs_nonneg _)
  simp [query,hh]

theorem local_loads (hn : 0 < N) (p : Law Hue) (hp : ∀ c, 0 < p.mass c)
    (hb : 0 < B) (hw : ∀ z, |w z| ≤ B) (he : 0 ≤ ε) :
    prob (product fun _ => p) (fun x => ¬ LocalLoads p w (ε*N^2*B) x) ≤
      20*(N:ℝ) * exp (-(ε^2)*N/1024) := by
  have ht := transfer (fun _ => p) (trials w) (fun _ => ε*N^2*B)
    (fun _ => ε/(512*N*B)) (fun _ => by positivity)
  refine le_trans ?_ (ht.trans (total_cost hn hb hw ε))
  unfold prob
  apply mono
  intro x
  split
  next hh => rw [if_pos (mt (local_of_transfer hp (by positivity)) hh)]
  split <;> norm_num

end RandomTree.Placement
