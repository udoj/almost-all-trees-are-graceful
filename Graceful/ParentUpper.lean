import Graceful.GroupBounds

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

def parentsTest (m : ℕ) : Test (Index m) Hue (Label m) where
  slots t := {(false,t)}
  want _ _ := 0
  weight _ := 1

theorem parents_bound (u : Index m) : exposure (parentsTest m) u ≤ 4 := by
  have hh : (univ.filter fun i : Label m => u = (false,i)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact congrArg Prod.snd ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  simp only [exposure,parentsTest,mem_singleton,abs_one,sum_boole]
  exact_mod_cast (hh.trans (by decide : 1 ≤ 4))

theorem parents_after {x y : Index m → Hue} {D : Finset (Index m)}
    (hy : encodes (Nat.succ_pos m) U y) (he : ∀ i ∉ D, x i = y i) :
    (profile U 0:ℝ) ≤ Colour.score (parentsTest m) x + (D.filter (live K)).card := by
  let A := univ.filter fun i : Label m => x (false,i) = 0
  let B := (D.filter (live K)).image Prod.snd
  have h : group U 0 ⊆ (A ∪ B).image Slot.parent := by
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    cases i with
    | pos _ | diff _ => simp [part] at hp
    | parent t =>
      refine mem_image.mpr ⟨t,mem_union.mpr ?_,rfl⟩
      by_cases ht : (false,t) ∈ D
      · exact .inr (mem_image.mpr ⟨(false,t),mem_filter.mpr ⟨ht,.inl rfl⟩,rfl⟩)
      exact .inl (mem_filter.mpr ⟨mem_univ _,(he _ ht).trans ((hy _).mp hi).2⟩)
  have hv : profile U 0 ≤ A.card + (D.filter (live K)).card :=
    (card_le_card h).trans (card_image_le.trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)))
  have hh : Colour.score (parentsTest m) x = A.card := by
    simp [Colour.score,parentsTest,Colour.hit,A,sum_boole]
  rw [hh]; exact_mod_cast hv

open Real
theorem Size.upper_parents (b : Size m K q ξ p) (hp : p.mass 0 = q) :
    Risk (m:=m) p K q ξ 1 (fun U => 5*profile U 0 ≤ m+1) := by
  let T := fun _ : Unit => parentsTest m
  let A := 2*((m:ℝ)+1)
  let δ := q^4*ξ/10000*m
  have hq := b.positive
  have hξ := b.frac
  have hm := b.mpos
  have ha : 0 < A := by unfold A; positivity
  have hc : (Fintype.card (Index m):ℝ) ≤ A := by simp [Index,Draw,A]
  have hh : ∀ j u, exposure (T j) u ≤ 4*A/A := fun _ u => by
    rw [mul_div_cancel_right₀ _ ha.ne']; exact parents_bound u
  have ht := Restricted.failure_tests (fun _ => p) T ha hc (by positivity) hh
    (show 0 < δ by unfold δ; positivity)
  have hu : -(δ^2)*A/(2*(4*A)^2) ≤ -(rate q ξ*m) := by
    have hx : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by have := b.N;omega)
    rw [div_le_iff₀ (by positivity)]
    have hy : A ≤ 4*(m:ℝ) := by unfold A;linarith only [hx]
    have hr := mul_le_mul_of_nonneg_left hy
      (show 0 ≤ (q^4*ξ/10000)^2*m*A by positivity)
    unfold rate δ
    linarith only [hr,show 0 ≤ (q^4*ξ/10000)^2*m^2*A by positivity]
  unfold Risk
  refine le_trans ?_ (ht.trans ?_)
  · apply prob_le
    rintro x ⟨U,⟨_,hn,y,D,hy,he,hd⟩,hu'⟩ hx
    have hb := (abs_lt.mp (hx ())).2
    have hf : forecast (fun _ => p) (parentsTest m) = ((m:ℝ)+1)*q := by
      simp [forecast,parentsTest,Label,hp]
    dsimp only [T,δ] at hb
    rw [hf] at hb
    have h1 := parents_after (K:=K) hy he
    have h2 := hd.full
    rw [show ((m+1:ℕ):ℝ)-1 = m by push_cast;ring] at h2
    have h3 : ξ*m ≤ m := b.lower.trans (by exact_mod_cast (show K ≤ m by
      have := b.upper;omega))
    have h4 := pow_le_one₀ hq.le b.qle (n:=4)
    have h5 := mul_le_mul h4 h3 (mul_pos hξ hm).le zero_le_one
    have h6 := mul_le_mul_of_nonneg_right b.sparse hm.le
    apply hu'
    exact_mod_cast (show 5*(profile U 0:ℝ) ≤ (m:ℝ)+1 by
      linarith only [hb,h1,h2,h5,h6,b.small,hm,mul_le_mul_of_nonneg_right h4 hm.le,
        mul_le_mul_of_nonneg_right b.small.le hm.le])
  simp only [Fintype.card_unit,Nat.cast_one,one_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) (by norm_num)

end RandomTree.Supply
