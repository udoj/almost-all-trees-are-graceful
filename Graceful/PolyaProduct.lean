import Graceful.RateLimits

/-! The multiset identity for a finite set of possible child subtrees. -/
noncomputable section
namespace RandomTree.Shapes
open Finset Filter
open scoped Classical Topology

variable {T : Type} {w : T → ℝ}

def multW (w : T → ℝ) (m : Multiset T) := (m.map w).prod

theorem multW_nonneg (hw : ∀ x, 0 ≤ w x) (m : Multiset T) : 0 ≤ multW w m := by
  induction m using Multiset.induction_on with
  | empty => simp [multW]
  | @cons x m ih =>
    rw [multW, Multiset.map_cons, Multiset.prod_cons]
    exact mul_nonneg (hw x) ih

/-- Separate the multiplicity of one possible child from the remaining children. -/
private def copies [DecidableEq T] (a : T) : (ℕ × {m : Multiset T // a ∉ m}) ≃ Multiset T where
  toFun p := Multiset.replicate p.1 a + p.2.val
  invFun m := (m.count a, ⟨m.filter (fun x => x ≠ a), fun ha => (Multiset.mem_filter.mp ha).2 rfl⟩)
  left_inv := by
    rintro ⟨n,m,hm⟩
    change ((Multiset.replicate n a + m).count a, _) = (n, _)
    have he : (Multiset.replicate n a + m).count a = n := by
      rw [Multiset.count_add, Multiset.count_replicate_self, Multiset.count_eq_zero.mpr hm, add_zero]
    apply Prod.ext he
    apply Subtype.ext
    have h := Multiset.filter_add_not (fun x => x = a) (Multiset.replicate n a + m)
    rw [Multiset.filter_eq' _ a, he] at h
    exact add_left_cancel h
  right_inv := by
    intro m
    have h := Multiset.filter_add_not (fun x => x = a) m
    rw [Multiset.filter_eq' m a] at h
    exact h

theorem multW_hasSum (hw : ∀ x, 0 ≤ w x) (hu : ∀ x, w x < 1) (S : Finset T) :
    HasSum (fun m : Multiset T => if (∀ x ∈ m, x ∈ S) then multW w m else 0)
      (∏ x ∈ S, (1-w x)⁻¹) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    apply (hasSum_ite_eq (0 : Multiset T) (1 : ℝ)).congr_fun
    intro m
    by_cases hm : m = 0
    · simp [hm, multW]
    obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero hm
    have h : ¬ ∀ x ∈ m, x ∈ (∅ : Finset T) := fun h => by simpa using h a ha
    rw [if_neg h, if_neg hm]
  | @insert a S ha ih =>
    let f := fun m : Multiset T => if (∀ x ∈ m, x ∈ S) then multW w m else 0
    have hf : Function.support f ⊆ {m | a ∉ m} := by
      intro m hm h
      exact hm (if_neg (fun (he : ∀ x ∈ m, x ∈ S) => ha (he _ h)))
    have hg := (hasSum_subtype_iff_of_support_subset hf).mpr ih
    have hp := hasSum_geometric_of_lt_one (hw a) (hu a)
    have hn : 0 ≤ f ∘ (Subtype.val : {m : Multiset T // a ∉ m} → Multiset T) := by
      intro m
      change 0 ≤ f m.val
      unfold f
      split
      · exact multW_nonneg hw _
      exact le_rfl
    have h := hp.mul hg (hp.summable.mul_of_nonneg hg.summable
      (fun i => pow_nonneg (hw a) i) hn)
    rw [prod_insert ha, ← (copies a).hasSum_iff]
    apply h.congr_fun
    rintro ⟨n,m,hm⟩
    have he : (∀ x ∈ Multiset.replicate n a + m, x ∈ insert a S) ↔ (∀ x ∈ m, x ∈ S) := by
      constructor
      · intro he x hx
        exact (mem_insert.mp (he x (Multiset.mem_add.mpr (Or.inr hx)))).resolve_left
          (fun h => hm (h ▸ hx))
      intro he x hx
      rcases Multiset.mem_add.mp hx with h'|h'
      · exact mem_insert.mpr (Or.inl (Multiset.mem_replicate.mp h').2)
      exact mem_insert_of_mem (he x h')
    change (if (∀ x ∈ Multiset.replicate n a + m, x ∈ insert a S)
      then multW w (Multiset.replicate n a + m) else 0) = (w a)^n * f m
    simp only [he, f, multW, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate, mul_ite, mul_zero]

theorem multW_lower (hw : ∀ x, 0 ≤ w x) (hu : ∀ x, w x < 1)
    (S : Finset T) {P : ℝ} (hP : ∀ F : Finset (Multiset T), ∑ m ∈ F, multW w m ≤ P) :
    (∏ x ∈ S, (1-w x)⁻¹) ≤ P := by
  apply le_of_tendsto (multW_hasSum hw hu S)
  filter_upwards with F
  refine le_trans (sum_le_sum ?_) (hP F)
  intro m _
  split
  · exact le_rfl
  exact multW_nonneg hw _

theorem multW_upper (hw : ∀ x, 0 ≤ w x) (hu : ∀ x, w x < 1)
    (S : Finset T) (F : Finset (Multiset T)) (hF : ∀ m ∈ F, ∀ x ∈ m, x ∈ S) :
    ∑ m ∈ F, multW w m ≤ ∏ x ∈ S, (1-w x)⁻¹ := by
  have h := multW_hasSum hw hu S
  rw [← h.tsum_eq]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (h.summable.sum_le_tsum F ?_)
  · intro m hm
    exact (if_pos (hF m hm)).symm
  intro m _
  split
  · exact multW_nonneg hw _
  exact le_rfl

end RandomTree.Shapes
