import Graceful.ShapePruneChildren

/-! The two possible extensions of a marked obstruction have weight
multipliers z and z². Their geometric sum bounds the mass of all bad roots. -/
noncomputable section
namespace RandomTree.Shapes.Species
open Finset
open scoped Classical
variable {T : Type} (S : Species T)

private theorem wt_union_le (w : T → ℝ) (hw : ∀ x, 0 ≤ w x) (A B : Finset T) :
    ∑ x ∈ A ∪ B, w x ≤ (∑ x ∈ A, w x) + ∑ x ∈ B, w x := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => hw i)

private theorem unary_size (y : T) : S.size (S.root {y}) = S.size y + 1 := by
  simp [S.root_size]

private theorem binary_size (y : T) :
    S.size (S.root {S.root 0,y}) = S.size y + 2 := by
  simp [S.root_size]
  omega

private theorem bad_cover (n : ℕ) :
    (S.box (n+1)).filter S.Bad ⊆ (S.box (n+1)).filter S.Block ∪
      ((S.box n).filter S.Bad).image (fun y => S.root {y}) ∪
      ((S.box n).filter S.Bad).image (fun y => S.root {S.root 0,y}) := by
  intro x hx
  obtain ⟨hb,hh⟩ := mem_filter.mp hx
  have hsz := S.mem_box.mp hb
  rcases S.bad_step hh with h|⟨y,hy,rfl⟩|⟨y,hy,rfl⟩
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hb,h⟩))
  · rw [S.unary_size] at hsz
    exact mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨y,mem_filter.mpr ⟨S.mem_box.mpr (by omega),hy⟩,rfl⟩))
  · rw [S.binary_size] at hsz
    exact mem_union_right _
      (mem_image.mpr ⟨y,mem_filter.mpr ⟨S.mem_box.mpr (by omega),hy⟩,rfl⟩)

theorem bad_sum {z : ℝ} (hz : 0 < z) (hz' : z + z^2 < 1)
    (hh : Summable fun x : T => if S.Block x then z ^ S.size x else (0:ℝ)) :
    (Summable fun x : T => if S.Bad x then z ^ S.size x else (0:ℝ)) ∧
    (∑' x : T, if S.Bad x then z ^ S.size x else 0) ≤
      (∑' x : T, if S.Block x then z ^ S.size x else 0) / (1-z-z^2) := by
  let w : T → ℝ := fun x => z ^ S.size x
  let B := ∑' x : T, if S.Block x then w x else 0
  let M := B / (1-z-z^2)
  have hw (x : T) : 0 ≤ w x := (pow_pos hz _).le
  have hb (x : T) : 0 ≤ if S.Block x then w x else 0 := by split <;> simp [hw]
  have hB : 0 ≤ B := tsum_nonneg hb
  have hgap : 0 < 1-z-z^2 := by linarith only [hz']
  have hM : 0 ≤ M := div_nonneg hB hgap.le
  have hfixed : B + M*z + M*z^2 = M := by
    have he : M*(1-z-z^2) = B := div_mul_cancel₀ B hgap.ne'
    linarith only [he]
  have bound (n : ℕ) : ∑ x ∈ (S.box n).filter S.Bad, w x ≤ M := by
    induction n with
    | zero =>
      have h₀ : S.box 0 = ∅ := eq_empty_iff_forall_not_mem.mpr fun x hx =>
        (not_le_of_gt (S.pos x)) (S.mem_box.mp hx)
      simpa [h₀] using hM
    | succ n ih =>
      let A := (S.box n).filter S.Bad
      let D := (S.box (n+1)).filter S.Block
      let U := A.image (fun y => S.root {y})
      let V := A.image (fun y => S.root {S.root 0,y})
      have hD : ∑ x ∈ D, w x ≤ B := by
        unfold D
        rw [sum_filter]
        exact hh.sum_le_tsum _ (fun x _ => hb x)
      have hU : ∑ x ∈ U, w x ≤ M*z := by
        refine (sum_image_le_of_nonneg (fun x _ => hw x)).trans ?_
        apply le_trans _ (mul_le_mul_of_nonneg_right ih hz.le)
        rw [sum_mul]
        exact sum_le_sum (fun i _ => by simp only [w,S.unary_size,pow_succ,le_refl])
      have hV : ∑ x ∈ V, w x ≤ M*z^2 := by
        refine (sum_image_le_of_nonneg (fun x _ => hw x)).trans ?_
        apply le_trans _ (mul_le_mul_of_nonneg_right ih (sq_nonneg z))
        rw [sum_mul]
        exact sum_le_sum (fun i _ => by simp only [w,S.binary_size,pow_add,le_refl])
      apply le_trans (sum_le_sum_of_subset_of_nonneg (S.bad_cover n) (fun i _ _ => hw i))
      apply le_trans (wt_union_le w hw (D ∪ U) V)
      exact (add_le_add ((wt_union_le w hw D U).trans (add_le_add hD hU)) hV).trans hfixed.le
  have hall (A : Finset T) : (∑ x ∈ A, if S.Bad x then w x else 0) ≤ M := by
    rw [← sum_filter]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hw i)) (bound (A.sup S.size))
    exact filter_subset_filter _ (fun i hi => S.mem_box.mpr (le_sup hi))
  have hnonneg (i : T) : 0 ≤ if S.Bad i then w i else 0 := by
    split <;> simp [hw]
  have hsum := summable_of_sum_le hnonneg hall
  exact ⟨hsum, hsum.tsum_le_of_sum_le hall⟩

end RandomTree.Shapes.Species
