import Graceful.Attach
import Graceful.Reserve

noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Slot
open scoped Classical
variable {N m n : ℕ} {U : Slot N → Prop} {W : Type} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
theorem Stock.populate (h : Stock U m) {j : Fin 3} (t : Fin n → Finset W) (f : W → Slot N)
    (hf : ∀ w, eligible (f w) ∧ part (f w) = j) :
    Make U m (4*n + 50*(∑ i, (t i).card)) (fun A =>
      ∃ (H : Fin n → W → Bag N) (D : Fin n → Bag N),
        (∀ i, ∀ w ∈ t i, Flexible (H i w) (D i + unitSlot (f w))) ∧ A = privateSlots t H D) := by
  have h₁ := make_sum (@univ (Fin n) _) (fun _ => 4) (fun _ => supports j) (fun _ _ => h.four j)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm n 4] at h₁
  apply h₁.seq
  rintro _ ⟨D,hD,rfl⟩
  let p := fun i w A => Flexible A (D i + unitSlot (f w))
  have h₂ (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) :=
    make_sum (t i) (fun _ => 50) (p i) (fun w _ =>
      h.attach (hD i (mem_univ _) _ (hf w).1 (hf w).2))
  have h₃ := make_sum univ _ _ h₂
  simp only [sum_const,smul_eq_mul,mul_comm _ 50,← mul_sum] at h₃
  apply h₃.map
  rintro _ ⟨A,hA,rfl⟩
  choose H hH hH' using fun i => hA i (mem_univ i)
  refine ⟨H,D,hH,?_⟩
  rw [privateSlots,sum_add_distrib,add_comm]
  exact congrArg (· + ∑ i, D i) (sum_congr rfl fun i _ => hH' i)

theorem Stock.fixed_part (h : Stock U m) {j : Fin 3} {R Q : Finset W} {l : ℕ}
    (hp : R ∪ Q = univ) (hd : Disjoint R Q) (hr : 2*Q.card ≤ R.card)
    (hq : 1 ≤ Q.card) (hl : 2*l ≤ Q.card) (f : W → Slot N) (hi : Injective f)
    (hf : ∀ w, eligible (f w) ∧ part (f w) = j) :
    ∃ k ≤ 4804*(R.card+Q.card),
      Make U m k (fun A => CanOmit (A+bag (R.image f)) (Q.image f) l) := by
  obtain ⟨t,ht,hu⟩ := universal_reserve R Q l hp hd hr hq hl f hi
  refine ⟨_,?_,(h.populate t f hf).map ?_⟩
  · omega
  rintro _ ⟨H,D,hHD,rfl⟩
  exact hu H D hHD

theorem within_image {A S : Finset (Slot N)} (ha : A ⊆ S) :
    (within S A).image Subtype.val = A := by
  ext i
  constructor
  · intro hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hu).2
  intro hi
  exact mem_image.mpr ⟨⟨i,ha hi⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

theorem Stock.one_part (h : Stock U m) {j : Fin 3} {R Q : Finset (Slot N)} {l : ℕ}
    (hd : Disjoint R Q) (hr : 2*Q.card ≤ R.card) (hq : 1 ≤ Q.card) (hl : 2*l ≤ Q.card)
    (hf : ∀ w ∈ R ∪ Q, eligible w ∧ part w = j) :
    ∃ k ≤ 4804*(R.card+Q.card), Make U m k (fun A => CanOmit (A+bag R) Q l) := by
  let S := R ∪ Q
  have hs : R ⊆ S := subset_union_left
  have ht : Q ⊆ S := subset_union_right
  have h₁ : within S R ∪ within S Q = univ := by
    ext i
    simp only [within,mem_union,mem_filter,mem_univ,true_and,iff_true]
    exact mem_union.mp i.property
  have h₂ : Disjoint (within S R) (within S Q) := by
    apply disjoint_left.mpr
    exact fun i hi hj => disjoint_left.mp hd (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have h₃ := h.fixed_part (l:=l) h₁ h₂ (by rwa [within_card hs,within_card ht])
    (by rwa [within_card ht]) (by rwa [within_card ht]) Subtype.val Subtype.val_injective
    (fun i => hf _ i.property)
  rwa [within_image hs,within_image ht,within_card hs,within_card ht] at h₃

end RandomTree.Reserve
