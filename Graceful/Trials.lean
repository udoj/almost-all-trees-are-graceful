import Graceful.Pairs

/-! Focal-coordinate tests for the path a,x,y, with the focal colour untested.
The law on difference coordinates merges colours 0 and 2 as unavailable. -/
noncomputable section
namespace RandomTree.Placement
open Finset Function Colour
open scoped Classical
variable {N : ℕ}

abbrev Hue := Fin 3
abbrev Key (N : ℕ) := Role × Draw N

def law (q : ℝ) (hq : 0 < q) (hp : 3*q ≤ 1) : Law Hue where
  mass c := if c = 0 then q else if c = 1 then 2*q else 1-3*q
  pos c := by split <;> (try split) <;> linarith
  total := by
    simp [Hue,Fin.sum_univ_succ]
    ring

def colour (r : Role) : Hue := if r = 0 then 0 else 1

def wanted (z : Triple N) (i : Draw N) : Hue := if i = index z 0 then 0 else 1

def trials (w : Triple N → ℝ) (k : Key N) : Test (Draw N) Hue (Triple N) where
  slots z := others z k.1
  want := wanted
  weight z := if Injective (index z) ∧ index z k.1 = k.2 then w z else 0

theorem wanted_at {z : Triple N} (h : Injective (index z)) (r : Role) :
    wanted z (index z r) = colour r := by
  simp only [wanted,colour,h.eq_iff]

theorem trial_exposure {w : Triple N → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hw : ∀ z, |w z| ≤ B) (k : Key N) (i : Draw N) :
    exposure (trials w k) i ≤ 16*(N:ℝ)*B := by
  let S := univ.filter fun z : Triple N => index z k.1 = k.2 ∧ i ∈ others z k.1
  have hc : (S.card:ℝ) ≤ 16*(N:ℝ) := by exact_mod_cast shared_bound k.1 k.2 i
  apply le_trans _ (mul_le_mul_of_nonneg_right hc hb)
  rw [← nsmul_eq_mul,← sum_const]
  unfold S
  rw [sum_filter]
  apply sum_le_sum
  intro z _
  simp only [trials]
  split
  next hi =>
    split
    next he =>
      rw [if_pos ⟨he.2,hi⟩]
      exact hw z
    rw [abs_zero]
    split <;> first | exact le_rfl | exact hb
  next hi => simp [hi]

def accepted (y : Draw N → Hue) (z : Triple N) :=
  ∀ r, y (index z r) = colour r

def supported (y : Draw N → Hue) (g : Key N → ℝ) :=
  ∀ r i, y i ≠ colour r → g (r,i) = 0

def observed (w : Triple N → ℝ) (y : Draw N → Hue) (g : Key N → ℝ) :=
  ∑ z, if Injective (index z) ∧ accepted y z then w z * ∑ r, g (r,index z r) else 0

def predicted (p : Law Hue) (w : Triple N → ℝ) (g : Key N → ℝ) :=
  ∑ z, if Injective (index z) then
    w z * ∑ r, g (r,index z r) * ∏ s ∈ univ.erase r, p.mass (colour s) else 0

theorem regroup (w : Triple N → ℝ) (g : Key N → ℝ) (H : Role → Triple N → ℝ) :
    (∑ k, g k * ∑ z, (trials w k).weight z * H k.1 z) =
      ∑ z, if Injective (index z) then w z * ∑ r, g (r,index z r) * H r z else 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type]
  by_cases hz : Injective (index z)
  · rw [if_pos hz]
    apply sum_congr rfl
    intro r _
    simp only [trials,hz,true_and,ite_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
    ring
  simp [trials,hz]

theorem observed_sum (w : Triple N → ℝ) (y : Draw N → Hue) {g : Key N → ℝ}
    (hg : supported y g) :
    (∑ k, g k * Colour.score (trials w k) y) = observed w y g := by
  have hu := regroup w g (fun r z => hit (others z r) (wanted z) y)
  refine hu.trans ?_
  unfold observed
  apply sum_congr rfl
  intro z _
  by_cases hz : Injective (index z)
  · simp only [hz,true_and,if_true]
    have he (r : Role) :
        g (r,index z r) * hit (others z r) (wanted z) y =
          if accepted y z then g (r,index z r) else 0 := by
      by_cases ha : accepted y z
      · have hh : ∀ i ∈ others z r, y i = wanted z i := by
          intro i hi
          obtain ⟨s,_,rfl⟩ := mem_image.mp hi
          rw [wanted_at hz,ha s]
        rw [hit,if_pos hh,mul_one,if_pos ha]
      rw [if_neg ha,hit]
      split
      next hh =>
        have hn : y (index z r) ≠ colour r := by
          intro hv
          apply ha
          intro s
          by_cases hs : s = r
          · exact hs ▸ hv
          rw [hh _ (mem_image_of_mem _ (mem_erase.mpr ⟨hs,mem_univ _⟩)),wanted_at hz]
        rw [hg _ _ hn,zero_mul]
      rw [mul_zero]
    simp only [he]
    by_cases ha : accepted y z <;> simp [ha]
  simp [hz]

theorem predicted_sum (p : Law Hue) (w : Triple N → ℝ) (g : Key N → ℝ) :
    (∑ k, g k * forecast (fun _ => p) (trials w k)) = predicted p w g := by
  have hu := regroup w g (fun r z => ∏ i ∈ others z r, p.mass (wanted z i))
  refine hu.trans ?_
  unfold predicted
  apply sum_congr rfl
  intro z _
  by_cases hz : Injective (index z)
  · rw [if_pos hz,if_pos hz]
    congr 1
    apply sum_congr rfl
    intro r _
    rw [others,prod_image (fun _ _ _ _ he => hz he)]
    simp only [wanted_at hz]
  simp [hz]

end RandomTree.Placement
