import Graceful.LegalCube

noncomputable section
namespace RandomTree.Screen
open Finset Function Slot Placement
open scoped Classical
variable {N K d : ℕ} {x a : Fin N} {ε : ℝ}

def pairs (N d : ℕ) := univ.filter (fun p : Fin N × Fin N => distLabel p.1 p.2 = d)

theorem pairs_size (N : ℕ) (hd : 0 < d) : (pairs N d).card = 2*(N-d) := by
  let f : Bool × Fin (N-d) → Fin N × Fin N := fun p =>
    let i : Fin N := ⟨p.2.val,by omega⟩
    let j : Fin N := ⟨p.2.val+d,by omega⟩
    if p.1 then (i,j) else (j,i)
  have hf : Injective f := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    cases b <;> cases c <;> simp [f,Fin.ext_iff] at h ⊢ <;> omega
  have he : pairs N d = univ.image f := by
    ext ⟨i,j⟩
    simp only [pairs,mem_filter,mem_univ,true_and,mem_image,distLabel]
    constructor
    · intro h
      by_cases hij : i.val ≤ j.val
      · refine ⟨(true,⟨i.val,by omega⟩),?_⟩
        simp [f,Fin.ext_iff];omega
      refine ⟨(false,⟨j.val,by omega⟩),?_⟩
      simp [f,Fin.ext_iff];omega
    rintro ⟨⟨b,k⟩,h⟩
    cases b <;> simp [f,Fin.ext_iff] at h <;> omega
  rw [he,card_image_of_injective _ hf]
  simp

def atom (N : ℕ) (ε : ℝ) := ε/(2*(N:ℝ)^2)
def flat (K : ℕ) (ε : ℝ) (z : Triple N) :=
  if good3 K z.2.1 z.1 z.2.2 then atom N ε else 0

theorem flat_rev (K : ℕ) (ε : ℝ) (a x y : Fin N) : flat K ε (a,x,y) = flat K ε (y,x,a) := by
  have he : good3 K x a y ↔ good3 K x y a := ⟨good3.swap,good3.swap⟩
  simp [flat,he]

theorem flat_nn (he : 0 < ε) (z : Triple N) : 0 ≤ flat K ε z := by
  unfold flat atom
  split <;> positivity

theorem flat_le (he : 0 < ε) (z : Triple N) : flat K ε z ≤ atom N ε := by
  unfold flat atom
  split <;> first | exact le_rfl | positivity

theorem flat_sum_y (he : 0 < ε) (hx : edgeOK K x a) :
    ((N:ℝ)-(2*K+5))*atom N ε ≤ ∑ y, flat K ε (a,x,y) := by
  have hc : (N:ℝ) ≤ ((univ.filter (fun y => edgeOK K x y ∧ distLabel x y ≠ distLabel x a)).card:ℝ)
      + (2*K+5) := by exact_mod_cast alternatives (K:=K) x (distLabel x a)
  have hh (y : Fin N) : good3 K x a y ↔
      edgeOK K x y ∧ distLabel x y ≠ distLabel x a := by simp [good3,hx,ne_comm]
  simp only [flat,hh,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (by unfold atom;positivity)

theorem flat_sum_x (he : 0 < ε) (hk : 2*K+5 ≤ N) (x : Fin N) :
    ((N:ℝ)-(2*K+5))^2*atom N ε ≤ ∑ a, ∑ y, flat K ε (a,x,y) := by
  let S := univ.filter fun a : Fin N => edgeOK K x a ∧ distLabel x a ≠ 0
  have hc : (N:ℝ) ≤ S.card + (2*(K:ℝ)+5) := by exact_mod_cast alternatives (K:=K) x 0
  have hh : 2*(K:ℝ)+5 ≤ N := by exact_mod_cast hk
  have hp := sub_nonneg.mpr hh
  have hu := sum_le_sum (s:=S) (fun a ha => flat_sum_y he (mem_filter.mp ha).2.1)
  rw [sum_const,nsmul_eq_mul] at hu
  refine le_trans ?_ (hu.trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun a _ _ => sum_nonneg fun y _ => flat_nn he (a,x,y))))
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by unfold atom;positivity)

theorem flat_total (he : 0 < ε) (hk : 2*K+5 ≤ N) :
    (N:ℝ)*((N:ℝ)-(2*K+5))^2*atom N ε ≤ ∑ z : Triple N, flat K ε z := by
  simp only [Triple,Fintype.sum_prod_type]
  rw [sum_comm,mul_assoc]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) fun x _ => flat_sum_x he hk x

end RandomTree.Screen
