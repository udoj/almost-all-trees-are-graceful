import Graceful.PolyaIdentities
import Graceful.ShapeStats

/-! Exponential weights for the number of vertices visited. Multiplying
the weights of all branches is the same as delaying the stopping rule
by one generation. -/
noncomputable section
namespace RandomTree.Shapes.Species
open Finset Filter
open scoped Classical Topology
variable {T : Type} (S : Species T) {r z a : ℝ} {f g : T → ℕ} {L : ℕ}

def liftCount (f : T → ℕ) (x : T) := ((S.kids x).map f).sum + 1

def wt (z a : ℝ) (f : T → ℕ) (x : T) : ℝ := z^S.size x * a^f x

theorem wt_lift (z a : ℝ) (f : T → ℕ) (x : T) :
    S.wt z a (S.liftCount f) x = z*a*multW (S.wt z a f) (S.kids x) := by
  unfold wt liftCount
  rw [multW_mul,multW_pow,multW_pow,S.size_eq x,pow_succ,pow_succ]
  ring

theorem lift_le (hf : ∀ x, f x ≤ S.size x) (x : T) : S.liftCount f x ≤ S.size x := by
  rw [S.size_eq x]
  exact Nat.add_le_add_right (Multiset.sum_map_le_sum_map _ _ (fun i _ => hf i)) 1

theorem span_le (L : ℕ) (x : T) : S.span L x ≤ S.size x := by
  rw [S.span_eq]
  split
  · exact S.pos x
  rw [S.size_eq x]
  apply Nat.add_le_add_right
  exact Multiset.sum_map_le_sum_map _ _ (fun i hi => span_le L i)
termination_by S.size x
decreasing_by exact S.smaller hi

theorem delay_le (L i : ℕ) (x : T) : S.delay L i x ≤ S.size x := by
  induction i generalizing x with
  | zero => exact S.span_le L x
  | succ i ih => exact S.lift_le ih x

theorem span_small (x : T) (hx : S.size x ≤ L+1) : S.span L x = S.bare x := by
  rw [S.span_eq,S.bare_eq]
  simp only [hx,and_true]
  split
  · rfl
  congr 2
  exact Multiset.map_congr rfl (fun i hi => span_small i (le_trans (S.smaller hi).le hx))
termination_by S.size x
decreasing_by exact S.smaller hi

theorem wt_nonneg (hz : 0 < z) (ha : 1 ≤ a) (f : T → ℕ) (x : T) :
    0 ≤ S.wt z a f x := by unfold wt;positivity

theorem wt_bound (hz : 0 < z) (ha : 1 ≤ a) (hf : ∀ x, f x ≤ S.size x) (x : T) :
    S.wt z a f x ≤ (z*a)^S.size x := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (hf x)) (by positivity)

theorem wt_small (hz : 0 < z) (ha : 1 ≤ a) (hza : z*a < 1) (hf : ∀ x, f x ≤ S.size x)
    (x : T) : S.wt z a f x ≤ z*a :=
  (S.wt_bound hz ha hf x).trans (pow_le_of_le_one (by positivity) hza.le (S.pos x).ne')

theorem lift_sum (hz : 0 < z) (ha : 1 ≤ a) (hza : z*a < 1)
    (hf : ∀ x, f x ≤ S.size x) (hs : Summable (S.wt z a f)) :
    Summable (S.wt z a (S.liftCount f)) := by
  have hh := multW_summable (S.wt_nonneg hz ha f) hza (S.wt_small hz ha hza hf) hs
  have hh' := (hh.comp_injective S.kids.injective).mul_left (z*a)
  exact hh'.congr fun x => (S.wt_lift z a f x).symm

theorem delay_sum (hz : 0 < z) (ha : 1 ≤ a) (hza : z*a < 1)
    (hs : Summable (S.wt z a (S.span L))) (i : ℕ) :
    Summable (S.wt z a (S.delay L i)) := by
  induction i with
  | zero => exact hs
  | succ i ih => exact S.lift_sum hz ha hza (S.delay_le L i) ih

end RandomTree.Shapes.Species
