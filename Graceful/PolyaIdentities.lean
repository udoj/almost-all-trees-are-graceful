import Graceful.PolyaRatio
import Graceful.ShapeSpecies

noncomputable section
namespace RandomTree.Shapes
open Finset Filter
open scoped Classical Topology

variable {T : Type}

theorem multW_mul (u v : T → ℝ) (m : Multiset T) :
    multW (fun x => u x * v x) m = multW u m * multW v m := by
  induction m using Multiset.induction_on with
  | empty => simp [multW]
  | @cons x m ih =>
    unfold multW at *
    simp only [Multiset.map_cons,Multiset.prod_cons,ih]
    ring

theorem multW_pow (a : ℝ) (f : T → ℕ) (m : Multiset T) :
    multW (fun x => a ^ f x) m = a ^ (m.map f).sum := by
  induction m using Multiset.induction_on with
  | empty => simp [multW]
  | @cons x m ih =>
    unfold multW at *
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,ih,pow_add]

namespace Species
variable (S : Species T)

theorem root_weight (r : ℝ) (x : T) :
    r ^ S.size x = r * multW (fun y => r ^ S.size y) (S.kids x) := by
  rw [multW_pow, S.size_eq x, pow_succ']

theorem box_upper {w : T → ℝ} (hw : ∀ x, 0 ≤ w x) (hu : ∀ x, w x < 1) (n : ℕ) :
    (∑ x ∈ S.box (n+1), multW w (S.kids x)) ≤ ∏ x ∈ S.box n, (1-w x)⁻¹ := by
  have h : ∀ m ∈ (S.box (n+1)).image S.kids, ∀ x ∈ m, x ∈ S.box n := by
    intro m hm x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
    exact S.mem_box.mpr (Nat.le_of_lt_succ ((S.smaller hx).trans_le (S.mem_box.mp hy)))
  have hu' := multW_upper hw hu _ _ h
  rw [sum_image (fun _ _ _ _ he => S.kids.injective he)] at hu'
  exact hu'

theorem box_lower {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hs : Summable (fun x : T => r ^ S.size x)) (n : ℕ) :
    r * (∏ x ∈ S.box n, (1-r^S.size x)⁻¹) ≤ ∑' x, r^S.size x := by
  rw [mul_comm, ← le_div_iff₀ hr]
  refine multW_lower (w:=fun x => r^S.size x) (fun _ => by positivity)
    (fun x => pow_lt_one₀ hr.le hr' (S.pos x).ne') (S.box n) ?_
  intro F
  rw [le_div_iff₀ hr, mul_comm, mul_sum]
  have h := hs.sum_le_tsum (F.image S.kids.symm) fun x _ => pow_nonneg hr.le (S.size x)
  rw [sum_image (fun _ _ _ _ he => S.kids.symm.injective he)] at h
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro m _
  rw [S.root_weight r (S.kids.symm m), S.kids.apply_symm_apply]

theorem box_cofinal : Tendsto S.box atTop atTop := by
  apply tendsto_atTop.mpr
  intro A
  refine (Finset.eventually_all A).mpr ?_
  intro x _
  exact (eventually_ge_atTop (S.size x)).mono fun n hn => S.mem_box.mpr hn

end Species
end RandomTree.Shapes
