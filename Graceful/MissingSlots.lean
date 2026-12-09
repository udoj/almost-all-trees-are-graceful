import Graceful.SmallEdits
import Graceful.Corrected
import Graceful.EarlyPaths
import Graceful.AfterEdits

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

variable {x : Index m → Hue}

def missing (K : ℕ) (U : Slots m) (x : Index m → Hue) :=
  (Screen.domain (m+1) K).filter fun i => x (atSlot m i) = tint i ∧ i ∉ U

theorem domain_live {i : Slot (m+1)} (hi : i ∈ Screen.domain (m+1) K) :
    inRange i ∧ live K (atSlot m i) := by
  cases i with
  | parent _ => exact ⟨trivial,.inl rfl⟩
  | pos _ => exact ⟨trivial,.inl rfl⟩
  | diff d =>
    have hh : 1 ≤ d ∧ d ≤ m-K := by simpa [Screen.domain] using hi
    have hm : d ≤ m := by omega
    rw [at_diff hm]
    simp [inRange,live,Placement.depth,lab_val hm];omega

theorem miss_injective : Set.InjOn (atSlot m) (↑(missing K U x)) := by
  intro i hi j hj he
  obtain ⟨h1,h2,_⟩ := mem_filter.mp hi
  obtain ⟨h3,h4,_⟩ := mem_filter.mp hj
  exact draw_inj (domain_live h1).1 (domain_live h3).1 he
    (h2.symm.trans ((congrArg x he).trans h4))

theorem miss_limits (h : Close K (tol q) U x) :
    ((missing K U x).card:ℝ) ≤ 3*tol q*m ∧
    ∀ d, diff d ∈ U → (((missing K U x).filter (Reserve.atEnd d)).card:ℝ) ≤ 5*tol q*(m-d:ℕ) := by
  obtain ⟨hu,y,D,hy,he,hd⟩ := h
  have hh (i) (hi : i ∈ missing K U x) : atSlot m i ∈ D.filter (live K) := by
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hi
    have ht := domain_live h1
    refine mem_filter.mpr ⟨?_,ht.2⟩
    by_contra hn
    exact h3 ((hy i).mpr ⟨ht.1,(he _ hn).symm.trans h2⟩)
  constructor
  · have h₁ := hd.full
    rw [show ((m+1:ℕ):ℝ)-1 = m by push_cast;ring] at h₁
    exact le_trans (Nat.cast_le.mpr (card_le_card_of_injOn _ hh miss_injective)) h₁
  intro d hdd
  have h1 : 1 ≤ d ∧ d ≤ m-K := by simpa [Screen.domain] using hu hdd
  refine le_trans (Nat.cast_le.mpr ?_) (hd.ends (m-d) (by omega))
  apply card_le_card_of_injOn (atSlot m) _ (miss_injective.mono (by
    intro i hi;exact (mem_filter.mp hi).1))
  intro i hi
  obtain ⟨hi,he'⟩ := mem_filter.mp hi
  obtain ⟨h2,h3⟩ := mem_filter.mp (hh i hi)
  refine mem_filter.mpr ⟨h2,h3,?_⟩
  cases i <;> simp [Reserve.atEnd,atSlot,draw,Placement.depth] at he' ⊢; omega

theorem reserve_data (a : Size m K q ξ p) (hk : 20*K ≤ m) (h : Close K (tol q) U x)
    (hc : U.card ≤ m+1) {γ : ℝ}
    (hg : ∀ i, γ*((m+1:ℕ):ℝ) ≤ (profile (Reserve.ordinarySlots U) i:ℝ)) :
    Reserve.Sparse U (missing K U x) p x q γ ξ := by
  have hm := a.N
  have hq := a.positive
  have ht := tol_pos hq
  have hd (d : ℕ) (hh : diff d ∈ U) : 1 ≤ d ∧ d ≤ m-K := by
    simpa [Screen.domain] using h.1 hh
  refine ⟨hc,hg,?_,?_,?_,?_,?_,?_⟩
  · push_cast
    linarith only [(miss_limits h).1,
      mul_le_mul_of_nonneg_right (tol_bounds q).2.2.1 a.mpos.le,
      mul_nonneg ht.le a.mpos.le,ht,(tol_bounds q).2.2.1]
  · intro hn i hi hn'
    by_contra hu
    apply hn'
    refine mem_filter.mpr ⟨?_,hi.2,hu⟩
    have hs := hi.1
    cases i <;> simp [Screen.domain,Reserve.Safe] at hs ⊢; omega
  · intro i hi hn'
    by_contra hu
    exact hn' (mem_filter.mpr ⟨by simp [Screen.domain],hi,hu⟩)
  · intro d hu
    have := hd d hu
    omega
  · intro d hu
    have := hd d hu
    rw [Nat.cast_add,Nat.cast_one]
    have hx : ξ ≤ 1 := by
      apply le_of_mul_le_mul_right _ a.mpos
      rw [one_mul]
      exact a.lower.trans (by exact_mod_cast (show K ≤ m by omega))
    have h1 : (K:ℝ)+1 ≤ ((m+1-d:ℕ):ℝ) := by exact_mod_cast (show K+1 ≤ m+1-d by omega)
    linarith only [a.lower,hx,h1]
  intro d hu
  have hh := (miss_limits h).2 d hu
  have hl : 20*tol q ≤ (p.mass 1)^2 := by
    linarith only [(tol_bounds q).2.2.2,ht,pow_le_pow_left₀ hq.le (a.mass 1) 2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show ((m-d:ℕ):ℝ) ≤ ((m+1-d:ℕ):ℝ) by exact_mod_cast Nat.sub_le_sub_right (Nat.le_succ m) d)
    (sq_nonneg (p.mass 1)))
  linarith only [hh,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) (m-d))]

end RandomTree.Supply
