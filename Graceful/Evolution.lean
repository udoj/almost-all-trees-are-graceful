import Graceful.Incidence
import Graceful.Drift

/-! The same identity applies to a vertex load and to a weighted objective. -/
noncomputable section
namespace RandomTree.Rounding
open Finset Real
open scoped Classical
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
  (s : E → Finset V) (w : E → ℝ)

def Matching (M : Finset E) := ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (s e) (s f)
def Active (M : Finset E) (e : E) := ∀ f ∈ M, Disjoint (s e) (s f)

def weight (M : Finset E) (t : ℝ) (e : E) :=
  if Active s M e then w e * exp (((s e).card - (1:ℝ))*t) else 0

def residual (x : E → ℝ) (e : E) := amount s x (s e) - (s e).card
def removal (x c : E → ℝ) (f : E) := amount s (fun e => x e * c e) (s f)

def discrepancy (c : E → ℝ) (a : ℝ → ℝ) (b : ℝ) : Value E :=
  fun M t => (∑ e ∈ M, c e) + (∑ e, a t * weight s w M t e * c e) - b

def charge (x c : E → ℝ) (a : ℝ) (f : E) := c f - a * removal s x c f

variable {s w} {M : Finset E} {t : ℝ} {f : E}

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem active_of_ne (h : weight s w M t f ≠ 0) : Active s M f := by
  unfold weight at h
  split at h
  · assumption
  exact False.elim (h rfl)

omit [Fintype E] [DecidableEq V] in
theorem active_insert (h : Matching s M) (ha : Active s M f) : Matching s (insert f M) := by
  intro u hu v hv hn
  rcases mem_insert.mp hu with rfl|h₁ <;> rcases mem_insert.mp hv with rfl|h₂
  · exact False.elim (hn rfl)
  · exact ha _ h₂
  · exact (ha _ h₁).symm
  exact h _ h₁ _ h₂ hn

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem active_new (hs : (s f).Nonempty) (ha : Active s M f) : f ∉ M := by
  intro hf
  obtain ⟨v,hv⟩ := hs
  exact disjoint_left.mp (ha f hf) hv hv

omit [Fintype E] in
theorem weight_after (s : E → Finset V) (w : E → ℝ) (M : Finset E) (t : ℝ) (f e : E) :
    weight s w (insert f M) t e =
      weight s w M t e - weight s w M t e * hit s (s f) e := by
  by_cases hh : Disjoint (s e) (s f)
  · simp [weight,Active,hit,hh,hh.symm]
  have he : ¬Disjoint (s f) (s e) := fun h => hh h.symm
  simp [weight,Active,hit,hh,he]

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem weight_deriv (s : E → Finset V) (w : E → ℝ) (M : Finset E) (t : ℝ) (e : E) :
    HasDerivAt (fun u => weight s w M u e) (weight s w M t e * ((s e).card - (1:ℝ))) t := by
  by_cases h : Active s M e
  · simp only [weight,h,if_true]
    convert (((hasDerivAt_id' t).const_mul ((s e).card - (1:ℝ))).exp.const_mul (w e)) using 1
    ring
  simp only [weight,h,if_false,zero_mul]
  exact hasDerivAt_const _ _

omit [DecidableEq E] [DecidableEq V] in
theorem discrepancy_deriv (s : E → Finset V) (w c : E → ℝ) (M : Finset E) (b : ℝ)
    {a : ℝ → ℝ} (ha : HasDerivAt a (a t - 1) t) :
    HasDerivAt (discrepancy s w c a b M)
      (∑ e, (a t * (s e).card - 1)*weight s w M t e*c e) t := by
  have hh (e : E) (_ : e ∈ univ) : HasDerivAt (fun u => a u * weight s w M u e * c e)
      ((a t * (s e).card - 1)*weight s w M t e*c e) t := by
    convert (ha.mul (weight_deriv s w M t e)).mul_const (c e) using 1
    ring
  exact ((HasDerivAt.sum hh).const_add (∑ e ∈ M, c e)).sub_const b

theorem discrepancy_after (hs : (s f).Nonempty) (h : weight s w M t f ≠ 0)
    (c : E → ℝ) (a : ℝ → ℝ) (b : ℝ) :
    discrepancy s w c a b (insert f M) t - discrepancy s w c a b M t =
      charge s (weight s w M t) c (a t) f := by
  have he : (∑ e, a t * weight s w (insert f M) t e * c e) =
      (∑ e, a t * weight s w M t e * c e) - a t * removal s (weight s w M t) c f := by
    rw [removal,amount,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    rw [weight_after]
    ring
  rw [discrepancy,discrepancy,he,sum_insert (active_new hs (active_of_ne h)),charge]
  ring

omit [DecidableEq E] in
theorem removal_sum (s : E → Finset V) (x c : E → ℝ) :
    (∑ f, x f * removal s x c f) = ∑ e, x e * c e * amount s x (s e) := by
  simp only [removal,amount,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro f _
  rw [hit_symm s f e]
  ring

omit [DecidableEq E] in
theorem derivative_cancel (s : E → Finset V) (x c : E → ℝ) (a : ℝ) :
    (∑ e, (a * (s e).card - 1)*x e*c e) + (∑ e, x e * charge s x c a e) =
      ∑ e, x e * (-a * c e * residual s x e) := by
  have he : (∑ e, x e * charge s x c a e) =
      (∑ e, x e*c e) - a * ∑ e, x e*removal s x c e := by
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    unfold charge
    ring
  rw [he,removal_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  unfold residual
  ring

theorem discrepancy_drift (hs : ∀ e, (s e).Nonempty) (w c : E → ℝ) (M : Finset E) (b : ℝ)
    {a : ℝ → ℝ} (ha : HasDerivAt a (a t - 1) t) :
    let x := weight s w M t
    let d := discrepancy s w c a b
    Drift x M t (fun S u => d S u ^ 2)
      (2*d M t*(∑ e, x e * (-a t * c e * residual s x e)) +
        ∑ e, x e * (charge s x c (a t) e)^2) :=
  drift_square (discrepancy_deriv s w c M b ha)
    (fun e h => discrepancy_after (hs e) h c a b)
    (derivative_cancel s (weight s w M t) c (a t))

end RandomTree.Rounding
