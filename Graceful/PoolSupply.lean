import Graceful.PoolOverlap

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

variable (a : Size m K q ξ p)

def Size.pools (a : Size m K q ξ p) (hs : U ⊆ Screen.domain (m+1) K)
    (ha : ManyArms U q) (hp : ManyPairs U K q) : Pools (regular U) where
  F := family U
  through := through
  other := other
  μ := density5 q*ξ*(m:ℝ)^2
  ν := q^4/10^5*(m:ℝ)^2
  R := 4/density5 q
  positive := by
    have := Placement.density_pos a.positive
    have := a.frac
    have := a.mpos
    positivity
  den := by have := a.positive;have := a.mpos;positivity
  hR := by have := Placement.density_pos a.positive;positivity
  count := by
    intro i
    have hq := a.positive
    have h : density5 q ≤ density q := by
      unfold density density5
      linarith only [pow_le_pow_of_le_one a.positive.le a.qle (by decide : 4 ≤ 5),
        pow_nonneg a.positive.le 4]
    have hk : ξ*m ≤ width m i.val := a.lower.trans (by exact_mod_cast width_large a hs i)
    have hx := a.frac
    refine le_trans ?_ (a.pool_size ha hp hs i)
    rw [show density5 q*ξ*(m:ℝ)^2 = density5 q*(ξ*m)*m by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h hk (by positivity) (density_pos hq).le) a.mpos.le
  plentiful := by
    intro i hi
    have hh : (m:ℝ) ≤ 10*width m i.val := by exact_mod_cast width_small hi
    refine le_trans ?_ (a.pool_size ha hp hs i)
    unfold density
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ q^4*m by positivity)]
  overlap := fun l hl => a.overlap hs ha hp l hl

include a
theorem Size.parents :
    Risk (m:=m) p K q ξ 1 (fun U => q*m/2 ≤ (profile U 0:ℝ)) := by
  have hh := a.upper
  let S := range (m+1)
  let F := fun i => ({parent (lab m i)} : Slots m)
  have hr : Requests K m 1 S F := by
    refine ⟨by omega,by decide,?_,?_,?_⟩
    · exact (thin_empty (m:=m) S).num false (f:=id)
        (fun i hi => Nat.le_of_lt_succ (mem_range.mp hi)) injective_id.injOn
    · intro i hi u hu
      have he := mem_singleton.mp hu
      rw [he]
      exact valid_site false _ (.inl (by omega))
    intro i _
    simp [Reserve.Coherent,F]
  refine (hr.reliable a).weaken ?_
  intro V hv
  have ht : (kept S F V).card ≤ profile V 0 := by
    apply card_le_card_of_injOn (fun i => parent (lab m i))
    · intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).2 (by simp [F]),rfl⟩
    intro i hi j hj he
    have hu : i ≤ m := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    have hw : j ≤ m := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)
    simpa [lab_val hu,lab_val hw] using congrArg Fin.val (Slot.parent.inj he)
  simp only [S,card_range,Nat.cast_add,Nat.cast_one,pow_one] at hv
  refine le_trans ?_ (Nat.cast_le.mpr ht)
  linarith only [hv,mul_le_mul_of_nonneg_right
    (pow_le_of_le_one a.positive.le a.qle (by decide : 4 ≠ 0)) a.mpos.le,
    mul_nonneg a.positive.le a.mpos.le,a.positive]

end RandomTree.Supply
