import Graceful.Correction

/-! Transfers through common neighbours. An individual comparison exchanges
one slot. A pair of comparisons cancels an intermediate slot. -/
noncomputable section
namespace RandomTree.Fractional
open Finset
open scoped Classical
variable {I E J : Type} [Fintype I] [Fintype E] [Fintype J]
  {A : E → I → ℝ} {π : I → J} {O : Finset I}

structure Comparisons (A : E → I → ℝ) (π : I → J) (O : Finset I) where
  c : ℕ
  g : ℕ
  k : ℕ
  hc : 0 < c
  hg : 0 < g
  hk : 0 < k
  centre : J → Finset I
  size : ∀ j, (centre j).card = c
  via : I → I → Finset I
  links : I → I → Finset (E × E)
  reach : ∀ i ∈ O, ∀ t ∈ centre (π i), (via i t).card = g
  many : ∀ i ∈ O, ∀ t ∈ centre (π i), ∀ s ∈ via i t,
    (links i s).card = k ∧ (links t s).card = k
  exchange : ∀ i s, ∀ p ∈ links i s,
    ∀ l, A p.1 l - A p.2 l = basis i l - basis s l

variable (W : Comparisons A π O)

def Comparisons.rate : ℝ := ((W.c:ℝ)*W.g*W.k)⁻¹
def Comparisons.step (i s : I) : E → ℝ :=
  ∑ p ∈ W.links i s, (basis p.1 - basis p.2)
def Comparisons.passage (i : I) : E → ℝ :=
  W.rate • ∑ t ∈ W.centre (π i), ∑ s ∈ W.via i t, (W.step i s - W.step t s)

omit [Fintype I] [Fintype J] in
theorem load_basis (A : E → I → ℝ) (e : E) (l : I) :
    loads A (basis e) l = A e l := by simp [load_eq,basis]

omit [Fintype I] [Fintype J] in
theorem Comparisons.link_load (i s l : I) (hk : (W.links i s).card = W.k) :
    loads A (W.step i s) l = (W.k:ℝ) * (basis i l - basis s l) := by
  rw [step,map_sum,sum_apply]
  rw [sum_congr rfl (show ∀ p ∈ W.links i s, loads A (basis p.1 - basis p.2) l =
    basis i l - basis s l from fun p hp => by
      rw [map_sub,Pi.sub_apply,load_basis,load_basis,W.exchange i s p hp]),
      sum_const,nsmul_eq_mul,hk]

def Comparisons.transfers : Transfers A π O where
  t j l := (W.c:ℝ)⁻¹ * ∑ t ∈ W.centre j, basis t l
  move := W.passage
  acts := by
    intro i hi l
    have hh (t) (ht : t ∈ W.centre (π i)) :
        (∑ s ∈ W.via i t, loads A (W.step i s - W.step t s) l) =
        (W.g:ℝ)*W.k * (basis i l - basis t l) := by
      have h (s) (hs : s ∈ W.via i t) :
          loads A (W.step i s - W.step t s) l = (W.k:ℝ) * (basis i l - basis t l) := by
        obtain ⟨h₁,h₂⟩ := W.many i hi t ht s hs
        rw [map_sub,Pi.sub_apply,W.link_load i s l h₁,W.link_load t s l h₂]
        ring
      rw [sum_congr rfl h,sum_const,nsmul_eq_mul,W.reach i hi t ht,mul_assoc]
    change loads A (W.passage i) l = basis i l - _
    simp only [passage,map_smul,map_sum,Pi.smul_apply,smul_eq_mul,sum_apply]
    rw [sum_congr rfl hh,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,W.size,rate]
    have hc : (0:ℝ) < W.c := by exact_mod_cast W.hc
    have hk : (0:ℝ) < W.k := by exact_mod_cast W.hk
    have hg : (0:ℝ) < W.g := by exact_mod_cast W.hg
    field_simp
    ring

def Comparisons.count (i : I) (e : E) : ℝ :=
  ∑ s, ∑ p ∈ W.links i s, (basis p.1 e + basis p.2 e)
def Comparisons.uses (e : E) : ℝ := ∑ i, W.count i e

omit [Fintype E] [Fintype J] in
theorem Comparisons.count_bound (i : I) (e : E) :
    ∑ s, |W.step i s e| ≤ W.count i e := by
  apply sum_le_sum
  intro s _
  rw [step,sum_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p _
  have hp (a : E) : 0 ≤ basis a e := by unfold basis;split <;> simp
  rw [Pi.sub_apply]
  simpa only [abs_of_nonneg (hp _)] using abs_sub (basis p.1 e) (basis p.2 e)

omit [Fintype J] in
theorem Comparisons.traffic_le (e : E) :
    W.transfers.traffic e ≤ W.rate * (2*(Fintype.card I:ℝ)) * W.uses e := by
  have hr : 0 ≤ W.rate := by unfold rate;positivity
  have h₀ (i) : 0 ≤ W.count i e :=
    (sum_nonneg fun _ _ => abs_nonneg _).trans (W.count_bound i e)
  have h₁ (B : Finset I) : ∑ i ∈ B, W.count i e ≤ W.uses e :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => h₀ i
  have h₂ (B : Finset I) (i) : ∑ s ∈ B, |W.step i s e| ≤ W.count i e :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _).trans (W.count_bound i e)
  have hu : 0 ≤ W.uses e := sum_nonneg fun i _ => h₀ i
  have hrow (i : I) : |W.passage i e| ≤ W.rate * (Fintype.card I * W.count i e + W.uses e) := by
    simp only [passage,Pi.smul_apply,smul_eq_mul,sum_apply,Pi.sub_apply,abs_mul,abs_of_nonneg hr]
    apply mul_le_mul_of_nonneg_left _ hr
    apply (abs_sum_le_sum_abs _ _).trans
    have hb (t : I) : |∑ s ∈ W.via i t, (W.step i s e - W.step t s e)| ≤ W.count i e + W.count t e := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply (sum_le_sum fun s _ => abs_sub (W.step i s e) (W.step t s e)).trans
      rw [sum_add_distrib]
      exact add_le_add (h₂ _ i) (h₂ _ t)
    apply (sum_le_sum fun t _ => hb t).trans
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (h₀ i)) (h₁ _)
  unfold Transfers.traffic
  apply (sum_le_sum (s:=O) fun i _ => hrow i).trans
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (h₁ O) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ O)) hu)) hr)
  exact le_of_eq (by ring)

end RandomTree.Fractional
