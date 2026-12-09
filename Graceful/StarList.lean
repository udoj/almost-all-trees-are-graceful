import Graceful.ExtendedStar

/-! A list of labelled edges. All tips are distinct, and one tip is
the centre of a single further edge. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function
open scoped Classical
variable {N : ℕ} {G : SimpleGraph (Fin N)} {E : Type} [Fintype E]

structure StarList (N : ℕ) (E : Type) [Fintype E] where
  C : E → Fin N
  T : E → Fin N
  a : E
  b : E
  ne : a ≠ b
  joint : T a = C b
  overlap : ∀ i j, T i = C j → i = a ∧ j = b
  tips : Injective T
  gaps : Injective (fun i => distLabel (C i) (T i))
  cap : ∀ c, (univ.filter fun i => C i = c).card ≤ 8

namespace StarList
variable (P : StarList N E)

def bases := (univ.erase P.b).image P.C
def group (c : Fin N) := univ.filter fun i => P.C i = c
def leaves (c : Fin N) := (P.group c).image P.T
def gap (i : E) := distLabel (P.C i) (P.T i)
def owner (i : E) := if i = P.b then P.C P.a else P.C i
def labels (c : Fin N) :=
  if c = P.C P.a then insert (P.T P.b) (insert c (P.leaves c)) else insert c (P.leaves c)
def lens (c : Fin N) :=
  if c = P.C P.a then insert (P.gap P.b) ((P.leaves c).image (distLabel c))
    else (P.leaves c).image (distLabel c)

theorem owner_mem (i : E) : P.owner i ∈ P.bases := by
  unfold owner
  split
  · exact mem_image_of_mem _ (mem_erase.mpr ⟨P.ne,mem_univ _⟩)
  next hi => exact mem_image_of_mem _ (mem_erase.mpr ⟨hi,mem_univ _⟩)

theorem no_joint {c} (hc : c ∈ P.bases) {i} (he : P.T i = c) : False := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
  exact (mem_erase.mp hj).1 (P.overlap _ _ he).2

theorem not_leaf {c} (hc : c ∈ P.bases) : c ∉ P.leaves c := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_image.mp h
  exact P.no_joint hc hi

theorem gap_inj (c) : Set.InjOn (distLabel c) ↑(P.leaves c) := by
  intro i hi j hj hh
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hj
  apply congrArg P.T
  apply P.gaps
  simp only [(mem_filter.mp he).2,(mem_filter.mp hf).2,hh]

theorem leaf_owner {c} (hc : c ∈ P.bases) {i} (hi : P.C i = c) :
    P.owner i = c := by
  have hn : i ≠ P.b := fun he => P.no_joint hc (P.joint.trans (he ▸ hi))
  rw [owner,if_neg hn,hi]

theorem label_owner {c i} (hc : c ∈ P.bases) (hi : i ∈ P.labels c) :
    i = c ∨ ∃ e, P.T e = i ∧ P.owner e = c := by
  have hl (h : i ∈ insert c (P.leaves c)) : i = c ∨ ∃ e, P.T e = i ∧ P.owner e = c := by
    rcases mem_insert.mp h with h|h
    · exact Or.inl h
    obtain ⟨e,he,hh⟩ := mem_image.mp h
    exact Or.inr ⟨e,hh,P.leaf_owner hc (mem_filter.mp he).2⟩
  unfold labels at hi
  split at hi
  next h =>
    rcases mem_insert.mp hi with rfl|hi
    · exact Or.inr ⟨P.b,rfl,by simp [owner,h]⟩
    exact hl hi
  exact hl hi

theorem lens_owner {c m} (hc : c ∈ P.bases) (hi : m ∈ P.lens c) :
    ∃ e, P.gap e = m ∧ P.owner e = c := by
  have hl (h : m ∈ (P.leaves c).image (distLabel c)) :
      ∃ e, P.gap e = m ∧ P.owner e = c := by
    obtain ⟨i,hmem,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hmem
    have hh := (mem_filter.mp hj).2
    exact ⟨j,by rw [gap,hh],P.leaf_owner hc hh⟩
  unfold lens at hi
  split at hi
  next h =>
    rcases mem_insert.mp hi with rfl|hi
    · exact ⟨P.b,rfl,by simp [owner,h]⟩
    exact hl hi
  exact hl hi

theorem gap_mem (i) : P.gap i ∈ P.lens (P.owner i) := by
  by_cases h : i = P.b
  · simp [h,lens,owner]
  have hh : P.T i ∈ P.leaves (P.C i) := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have hu := mem_image_of_mem (distLabel (P.C i)) hh
  rw [owner,if_neg h,lens]
  split
  · exact mem_insert_of_mem hu
  exact hu

theorem label_apart {c d} (hc : c ∈ P.bases) (hd : d ∈ P.bases) (h : c ≠ d) :
    Disjoint (P.labels c) (P.labels d) := by
  refine disjoint_left.mpr ?_
  intro i hi hj
  rcases P.label_owner hc hi with h₁|⟨e,he,he'⟩ <;>
    rcases P.label_owner hd hj with h₂|⟨f,hf,hf'⟩
  · exact h (h₁.symm.trans h₂)
  · exact P.no_joint hc (hf.trans h₁)
  · exact P.no_joint hd (he.trans h₂)
  have heq := P.tips (he.trans hf.symm)
  exact h (he'.symm.trans ((congrArg P.owner heq).trans hf'))

theorem lens_apart {c d} (hc : c ∈ P.bases) (hd : d ∈ P.bases) (h : c ≠ d) :
    Disjoint (P.lens c) (P.lens d) := by
  refine disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨e,he,he'⟩ := P.lens_owner hc hi
  obtain ⟨f,hf,hf'⟩ := P.lens_owner hd hj
  have heq := P.gaps (he.trans hf.symm)
  exact h (he'.symm.trans ((congrArg P.owner heq).trans hf'))

end StarList
end RandomTree.Prune
