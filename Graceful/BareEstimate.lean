import Graceful.PolyaHitsBound
import Graceful.SpanWeights

/-! Mark the vertices reached before the first unary ancestor. The
contribution from a unary root gives an exact subtraction at each cutoff. -/
noncomputable section
namespace RandomTree.Shapes.Species
open Finset
open scoped Classical
variable {T : Type} (S : Species T) {r a : ℝ}

theorem bare_le (x : T) : S.bare x ≤ S.size x := by
  rw [← S.span_small (L:=S.size x) x (by omega)]
  exact S.span_le _ x

theorem bareWeight_ge (hr : 0 < r) (ha : 1 ≤ a) (x : T) :
    r ^ S.size x ≤ S.wt r a S.bare x :=
  le_mul_of_one_le_right (pow_nonneg hr.le _) (one_le_pow₀ ha)

private theorem unary_image (n : ℕ) :
    (S.box (n+1)).filter (fun x => (S.kids x).card = 1) =
      (S.box n).image (fun y => S.root {y}) := by
  ext x
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨y,hy⟩ := Multiset.card_eq_one.mp h
    have hs := S.mem_box.mp hx
    rw [S.size_eq x,hy] at hs
    exact ⟨y,S.mem_box.mpr (by simpa using hs),by rw [← hy,S.root_kids]⟩
  rintro ⟨y,hy,rfl⟩
  refine ⟨S.mem_box.mpr ?_, by simp⟩
  simpa [S.root_size] using S.mem_box.mp hy

private theorem unary_difference (w v : T → ℝ) (n : ℕ) :
    (∑ x ∈ S.box (n+1), if (S.kids x).card = 1 then
      multW w (S.kids x) - multW v (S.kids x) else 0) =
    ∑ x ∈ S.box n, (w x - v x) := by
  rw [← sum_filter,S.unary_image,sum_image]
  · simp [multW]
  intro x _ y _ h
  have hh := congrArg S.kids h
  simpa using hh

private theorem bare_root (r a : ℝ) (x : T) :
    S.wt r a S.bare x +
      r*a*(if (S.kids x).card = 1 then
        multW (S.wt r a S.bare) (S.kids x) - multW (fun y => r ^ S.size y) (S.kids x)
        else 0) =
      r*a*multW (S.wt r a S.bare) (S.kids x) := by
  by_cases h : (S.kids x).card = 1
  · rw [if_pos h]
    have he : S.wt r a S.bare x = r*a*multW (fun y => r ^ S.size y) (S.kids x) := by
      unfold wt
      rw [S.bare_eq x,if_pos h,pow_one,S.root_weight r x]
      ring
    rw [he]
    ring
  rw [if_neg h,mul_zero,add_zero]
  rw [← S.wt_lift]
  unfold wt
  rw [S.bare_eq x,if_neg h]
  rfl

theorem bare_sum (r a : ℝ) (n : ℕ) :
    (∑ x ∈ S.box (n+1), S.wt r a S.bare x) +
      r*a*(∑ x ∈ S.box n, (S.wt r a S.bare x - r ^ S.size x)) =
      r*a*∑ x ∈ S.box (n+1), multW (S.wt r a S.bare) (S.kids x) := by
  rw [← S.unary_difference (S.wt r a S.bare) (fun y => r ^ S.size y) n,
    mul_sum,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun x _ => S.bare_root _ _ x

end RandomTree.Shapes.Species
