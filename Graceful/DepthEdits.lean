import Graceful.Exposure
import Graceful.Nominal

/-! Cancellation of the depth in Section 3. No lower bound on the
ratio K/m occurs in the final estimate. -/
noncomputable section
namespace RandomTree.Placement
open Finset Function Colour
open scoped Classical
variable {N K : ℕ} {D : Finset (Draw N)} {u v : Triple N → ℝ} {q ε ρ : ℝ}

def Tame (K : ℕ) (w : Triple N → ℝ) :=
  ∀ z, w z ≠ 0 → ∀ r, live K (index z r)

theorem Tame.other (hw : Tame K u) {z : Triple N} (hz : u z ≠ 0) {r : Role}
    {j : Draw N} (hj : j ∈ others z r) : live K j := by
  obtain ⟨s,_,rfl⟩ := mem_image.mp hj
  exact hw z hz s

def tolerance (q ε : ℝ) := q^4 * ε^11 / 10^8

theorem uniform_impact (hn : 2 ≤ N) (he : 0 < ε) (hq : 0 < q) (hr : 0 ≤ ρ)
    (hs : SparseEdits K ρ D) (hu : Tame K u)
    (hw : ∀ z, |u z| ≤ ε/(2*q^4*((N:ℝ)-1)^2)) (r : Role) (i : Draw N) :
    impact u r i D ≤ 48*ρ*ε/q^4 := by
  have hn' : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hm : 0 < (N:ℝ)-1 := by linarith
  refine (impact_bound univ (D.filter (live K)) (B:=ε/(2*q^4*((N:ℝ)-1)^2))
    (by positivity) (fun z _ _ hz => ⟨⟨mem_univ _,mem_univ _,mem_univ _⟩,hw z,
      fun j hj hj' => mem_filter.mpr ⟨hj,hu.other hz hj'⟩⟩)).trans ?_
  rw [card_univ,Fintype.card_fin]
  have hc : 16*(N:ℝ) ≤ 32*((N:ℝ)-1) := by linarith
  refine (mul_le_mul hs.full (mul_le_mul_of_nonneg_right hc (by positivity))
    (by positivity) (by positivity)).trans ?_
  apply le_of_eq
  field_simp
  ring

def Localized (K : ℕ) (q ε : ℝ) (v : Triple N → ℝ) :=
  ∀ z, v z ≠ 0 → ∃ k : ℕ, K ≤ k ∧
    |v z| ≤ 20/(q^4*ε^9*(k:ℝ)^2) ∧
    ∀ s, k ≤ 3*depth (index z s) ∧ depth (index z s) ≤ 2*k

theorem local_impact (hk : 1 ≤ K) (he : 0 < ε) (hq : 0 < q) (hr : 0 ≤ ρ)
    (hs : SparseEdits K ρ D) (hv : Tame K v) (hl : Localized K q ε v)
    (r : Role) (i : Draw N) :
    impact v r i D ≤ 600000*ρ/(q^4*ε^9) := by
  let t := depth i
  by_cases h : K ≤ 3*t
  · have ht : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
    have h1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    let A := nearEnds N (6*t)
    let S := editsAt K (6*t) D
    have hh (z : Triple N) (_ : Injective (index z)) (hi : index z r = i) (hz : v z ≠ 0) :
        withinEnds A z ∧ |v z| ≤ 80/(q^4*ε^9*(t:ℝ)^2) ∧
          ∀ j ∈ D, j ∈ others z r → j ∈ S := by
      obtain ⟨k,hk',hcost,hdep⟩ := hl z hz
      have hz' := hdep r
      rw [hi] at hz'
      change k ≤ 3*t ∧ t ≤ 2*k at hz'
      have hd (s : Role) : depth (index z s) ≤ 6*t := (hdep s).2.trans (by omega)
      refine ⟨⟨mem_filter.mpr ⟨mem_univ _,hd 0⟩,mem_filter.mpr ⟨mem_univ _,hd 1⟩,
        mem_filter.mpr ⟨mem_univ _,hd 2⟩⟩,hcost.trans ?_,?_⟩
      · have hx : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
        have ht' : (t:ℝ) ≤ 2*k := by exact_mod_cast hz'.2
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le ht' 2)
          (show 0 ≤ q^4*ε^9 by positivity)]
      intro j hj hj'
      refine mem_filter.mpr ⟨hj,hv.other hz hj',?_⟩
      obtain ⟨s,_,rfl⟩ := mem_image.mp hj'
      exact hd s
    refine (impact_bound A S (by positivity) hh).trans ?_
    have hA : (A.card:ℝ) ≤ 14*t := by
      exact_mod_cast (show A.card ≤ 14*t from
        (nearEnds_size N (6*t)).trans (by omega))
    have hS : (S.card:ℝ) ≤ 30*ρ*t := by
      have hc := hs.ends (6*t) (by omega)
      push_cast at hc
      unfold S
      linarith only [hc]
    have hco : 16*(A.card:ℝ) ≤ 224*t := by linarith only [hA]
    refine (mul_le_mul hS (mul_le_mul_of_nonneg_right hco (by positivity))
      (by positivity) (by positivity)).trans ?_
    calc
      _ = (30*224*80)*ρ/(q^4*ε^9) := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  apply le_trans _ (show (0:ℝ) ≤ 600000*ρ/(q^4*ε^9) by positivity)
  apply impact_zero
  intro z _ hi
  by_contra hz
  obtain ⟨k,hh,_,hdep⟩ := hl z hz
  apply h
  exact hh.trans (by simpa only [hi,t] using (hdep r).1)

theorem sparse_impact (hn : 2 ≤ N) (hk : 1 ≤ K) (he : 0 < ε) (he' : ε ≤ 1)
    (hq : 0 < q) (hs : SparseEdits K (tolerance q ε) D) (hu : Tame K u)
    (hw : ∀ z, |u z| ≤ ε/(2*q^4*((N:ℝ)-1)^2)) (hv : Tame K v)
    (hl : Localized K q ε v) (r : Role) (i : Draw N) :
    impact (u+v) r i D ≤ ε^2/5 := by
  have ht : 0 ≤ tolerance q ε := by unfold tolerance;positivity
  refine (impact_add _ _ _ _ _).trans ((add_le_add
    (uniform_impact hn he hq ht hs hu hw r i) (local_impact hk he hq ht hs hv hl r i)).trans ?_)
  unfold tolerance
  calc
    _ = (48*ε^10+600000)*ε^2/10^8 := by field_simp; ring
    _ ≤ _ := by
      have hx := mul_le_mul_of_nonneg_right (pow_le_one₀ he.le he' (n:=10)) (sq_nonneg ε)
      linarith only [hx,sq_nonneg ε]

end RandomTree.Placement
