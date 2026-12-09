import Graceful.PolyaStability
import Graceful.BareGap
import Graceful.ShapeStats

/-! Penalize each occurrence of a given fringe tree H by a factor 1/2.
At the reference radius the product decreases strictly on the tree with unique branch H. -/
noncomputable section
namespace RandomTree.Shapes.Species
open Finset Filter
open scoped Classical Topology

variable {T : Type} (S : Species T) {r z t d : ℝ}

def hitWeight (H : T) (z : ℝ) (x : T) : ℝ := z ^ S.size x * (1/2:ℝ) ^ S.hits H x

theorem hit_pos (H : T) (hz : 0 < z) (x : T) : 0 < S.hitWeight H z x := by
  unfold hitWeight; positivity

theorem hit_bound (H : T) (hz : 0 ≤ z) (x : T) :
    S.hitWeight H z x ≤ z ^ S.size x :=
  mul_le_of_le_one_right (pow_nonneg hz _) (pow_le_one₀ (by norm_num) (by norm_num))

theorem hit_strict (H : T) (hz : 0 < z) : S.hitWeight H z H < z ^ S.size H := by
  have h : 0 < S.hits H H := by rw [S.hits_eq H H,if_pos rfl];omega
  exact mul_lt_of_lt_one_right (pow_pos hz _) (pow_lt_one₀ (by norm_num) (by norm_num) h.ne')

theorem hit_root (H : T) (z : ℝ) (x : T) :
    S.hitWeight H z x + (if x = H then S.hitWeight H z x else 0) =
      z * multW (S.hitWeight H z) (S.kids x) := by
  change _ = z * multW (fun y => z ^ S.size y * (1/2:ℝ) ^ S.hits H y) (S.kids x)
  rw [multW_mul, ← mul_assoc, ← S.root_weight z x, multW_pow]
  unfold hitWeight
  rw [S.hits_eq H x, pow_add]
  by_cases he : x = H <;> simp [he]
  ring

theorem hit_summable (hr : 0 < r) (hr' : r ≤ 1/2)
    (hs : Summable (fun x : T => r ^ S.size x)) (hm : (∑' x : T, r ^ S.size x) ≤ 1)
    (H : T) : ∃ z : ℝ, r < z ∧ Summable (S.hitWeight H z) := by
  let v := S.hitWeight H r
  have hr₁ : r < 1 := by linarith only [hr']
  have hv : ∀ x, 0 ≤ v x := fun x => (S.hit_pos H hr x).le
  have hu : ∀ x, v x < 1 := fun x =>
    (S.hit_bound H hr.le x).trans_lt (pow_lt_one₀ hr.le hr₁ (S.pos x).ne')
  let F := fun x => r * multW v (S.kids x)
  have hle (x) : F x ≤ r ^ S.size x := by
    rw [S.root_weight r x]
    exact mul_le_mul_of_nonneg_left (multW_mono hv (S.hit_bound H hr.le) _) hr.le
  have hlt : F (S.root {H}) < r ^ S.size (S.root {H}) := by
    rw [S.root_weight r (S.root {H})]
    simpa [F, multW, v] using mul_lt_mul_of_pos_left (S.hit_strict H hr) hr
  have hf : Summable F :=
    hs.of_nonneg_of_le (fun _ => mul_nonneg hr.le (multW_nonneg hv _)) hle
  have hB := (Summable.tsum_lt_tsum hle hlt hf hs).trans_le hm
  have hlim (x) : Tendsto (fun z => S.hitWeight H z x) (𝓝[>] r) (𝓝 (v x)) := by
    exact (continuousAt_id.pow _ |>.mul continuousAt_const).continuousWithinAt
  obtain ⟨z,hz,h⟩ := ((show ∀ᶠ z : ℝ in 𝓝[>] r, r < z from self_mem_nhdsWithin).and
    (S.stability hr hr₁ hv hu hf hB (a:=id) (u:=S.hitWeight H) nhdsWithin_le_nhds hlim)).exists
  have hp := hr.trans hz
  refine ⟨z,hz,(h (fun x => (S.hit_pos H hp x).le) (S.hit_bound H hp.le) ?_).1⟩
  intro x
  change S.hitWeight H z x ≤ z * multW (S.hitWeight H z) (S.kids x)
  rw [← S.hit_root]
  exact le_add_of_nonneg_right (by split;exact (S.hit_pos H hp x).le;exact le_rfl)

end RandomTree.Shapes.Species
