import Graceful.Inventory

/-! Select small flexible and permanent subsets after the edits.
Each test counts the members of a disjoint family contained in one
of the two subsets. The families may be different for each test. -/
noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Slot Colour Real Filter
open scoped Classical Topology
variable {N : ℕ} {A : Finset (Slot N)} {W : Finset (Finset (Slot N))}

def Pack (A : Finset (Slot N)) (W : Finset (Finset (Slot N))) :=
  (∀ Z ∈ W, Z ⊆ A) ∧ (∀ i, ((W.filter fun Z => i ∈ Z).card) ≤ 1)

def chosen (A : Finset (Slot N)) (x : ↥A → Hue) (c : Hue) :=
  (univ.filter fun i : ↥A => x i = c).image Subtype.val

theorem chosen_sub (x : ↥A → Hue) (c : Hue) : chosen A x c ⊆ A := by
  intro i hi
  obtain ⟨u,_,rfl⟩ := mem_image.mp hi
  exact u.property

theorem chosen_disjoint (x : ↥A → Hue) {c d : Hue} (h : c ≠ d) :
    Disjoint (chosen A x c) (chosen A x d) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,he⟩ := mem_image.mp hj
  have hh := Subtype.ext he
  subst v
  exact h ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)

def packet (A : Finset (Slot N)) (W : Finset (Finset (Slot N))) (c : Hue) :
    Test ↥A Hue ↥W where
  slots Z := within A Z.val
  want _ _ := c
  weight _ := 1

theorem packet_score (h : Pack A W) (c : Hue) (x : ↥A → Hue) :
    Colour.score (packet A W c) x = ((W.filter fun Z => Z ⊆ chosen A x c).card:ℝ) := by
  simp only [Colour.score,packet,one_mul,hit,sum_boole]
  have he : (univ.filter fun Z : ↥W => ∀ i ∈ within A Z.val, x i = c).image Subtype.val =
      W.filter fun Z => Z ⊆ chosen A x c := by
    ext Z
    constructor
    · intro hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      refine mem_filter.mpr ⟨u.property,?_⟩
      intro i hi
      let v : ↥A := ⟨i,h.1 u u.property hi⟩
      have hh := (mem_filter.mp hu).2 v (mem_filter.mpr ⟨mem_univ _,hi⟩)
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩
    intro hz
    obtain ⟨hz,hh⟩ := mem_filter.mp hz
    refine mem_image.mpr ⟨⟨Z,hz⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    intro i hi
    obtain ⟨u,hu,he⟩ := mem_image.mp (hh (mem_filter.mp hi).2)
    exact (congrArg x (Subtype.ext he)).symm.trans (mem_filter.mp hu).2
  rw [← he,card_image_of_injective _ Subtype.val_injective]

theorem packet_mean (h : Pack A W) (p : Law Hue) (c : Hue) :
    forecast (fun _ => p) (packet A W c) = ∑ Z ∈ W, p.mass c ^ Z.card := by
  simp only [forecast,packet,one_mul,prod_const]
  rw [← Finset.sum_attach W (fun Z => p.mass c ^ Z.card)]
  exact sum_congr rfl fun Z _ => by rw [within_card (h.1 Z Z.property)]

theorem packet_cost (h : Pack A W) (c : Hue) (i : ↥A) : exposure (packet A W c) i ≤ 1 := by
  simp only [exposure,packet,abs_one,sum_boole]
  have ht : (univ.filter fun Z : ↥W => i ∈ within A Z.val).card ≤ 1 := by
    apply card_le_one.mpr
    intro Z hZ V hV
    apply Subtype.ext
    exact card_le_one.mp (h.2 i) Z.val (mem_filter.mpr ⟨Z.property,(mem_filter.mp
      (mem_filter.mp hZ).2).2⟩) V.val (mem_filter.mpr ⟨V.property,(mem_filter.mp (mem_filter.mp hV).2).2⟩)
  exact_mod_cast ht

def errorProb (N : ℕ) (δ : ℝ) := 2*exp (-(δ^2)*N/(2*(N:ℝ)^2))

def close (W : Finset (Finset (Slot N))) (B : Finset (Slot N)) (a δ : ℝ) :=
  |((W.filter fun Z => Z ⊆ B).card:ℝ) - ∑ Z ∈ W, a ^ Z.card| < δ

theorem packet_bound (h : Pack A W) (p : Law Hue) (c : Hue) (hN : 0 < N)
    (ha : A.card ≤ N) {δ : ℝ} (hd : 0 < δ) :
    prob (product fun _ : ↥A => p) (fun x => ¬ close W (chosen A x c) (p.mass c) δ) ≤
      errorProb N δ := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have ht : (Fintype.card ↥A:ℝ) ≤ N := by simpa using ha
  have he (u : Unit) (i : ↥A) : exposure (packet A W c) i ≤ (N:ℝ)/N := by
    rw [div_self hn.ne']
    exact packet_cost h c i
  have hb := Restricted.failure_tests (fun _ : ↥A => p) (fun _ : Unit => packet A W c)
    hn ht hn he hd
  simpa [Accurate,close,errorProb,packet_score h,packet_mean h] using hb

theorem thin_family {I : Type} [Fintype I] (p : Law Hue) (c : I → Hue)
    (V : I → Finset (Finset (Slot N))) (h : ∀ i, Pack A (V i)) (hN : 0 < N)
    (ha : A.card ≤ N) {δ : ℝ} (hd : 0 < δ)
    (hb : (Fintype.card I:ℝ) * errorProb N δ < 1) :
    ∃ x : ↥A → Hue, ∀ i, close (V i) (chosen A x (c i)) (p.mass (c i)) δ := by
  let bad := fun i x => ¬ close (V i) (chosen A x (c i)) (p.mass (c i)) δ
  have ht := union_bound (product fun _ : ↥A => p) (fun x => ∃ i, bad i x) bad (fun _ hh => hh)
  have hh : (∑ i, prob (product fun _ : ↥A => p) (bad i)) ≤ (Fintype.card I:ℝ)*errorProb N δ := by
    rw [← nsmul_eq_mul,← card_univ,← sum_const]
    exact sum_le_sum fun i _ => packet_bound (h i) p (c i) hN ha hd
  obtain ⟨x,_,hx⟩ := positive_outcome (lt_of_le_of_lt (ht.trans hh) hb)
  exact ⟨x,fun i => by_contra fun he => hx ⟨i,he⟩⟩

end RandomTree.Reserve
