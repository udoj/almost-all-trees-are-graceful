import Graceful.DisjointPaths

noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Slot Colour
open scoped Classical
variable {N M l : ℕ} {A S : Finset (Slot N)} {a δ ε : ℝ} {J : Type} [Fintype J]

def thinningLaw (a : ℝ) (ha : 0 ≤ a) (hb : 4*a ≤ 1) : Law Hue where
  mass c := if c = 0 then a else if c = 1 then 3*a else 1-4*a
  pos c := by split <;> (try split) <;> linarith
  total := by simp [Hue,Fin.sum_univ_succ];ring

def fill (S : Finset (Slot N)) : Option ↥S → Task N
  | none => fun Z => Z.card = 5 ∧ Tiled (bag Z)
  | some i => fun Z => Z.card = 4 ∧ Tiled (unitSlot i.val + bag Z)

def abundantPaths (A S : Finset (Slot N)) (M : ℕ) :=
  ∀ i, many A (5*M) (fill S i)

theorem fill_size {i : Option ↥S} {Z : Finset (Slot N)} (h : fill S i Z) :
    1 ≤ Z.card ∧ Z.card ≤ 5 := by
  cases i <;> simp only [fill] at h <;> omega

def controlled (C : J → Finset (Slot N)) (A Q R : Finset (Slot N)) (a δ : ℝ) :=
  ∀ j, |(((A ∩ C j) ∩ Q).card:ℝ) - (A ∩ C j).card*a| < δ ∧
    |(((A ∩ C j) ∩ R).card:ℝ) - (A ∩ C j).card*(3*a)| < δ

def measured (A Q R : Finset (Slot N)) (a δ : ℝ) :=
  ∀ j, |(profile Q j:ℝ) - profile A j*a| < δ ∧
    |(profile R j:ℝ) - profile A j*(3*a)| < δ

theorem measured.sizes {Q R : Finset (Slot N)} (h : measured A Q R a δ)
    (hd : Disjoint R Q) (hr : R ⊆ A) (hq : Q ⊆ A) (he : ∀ i ∈ A, eligible i)
    (hs : ∀ j, 3*δ + 4*l + 1 ≤ (profile A j:ℝ)*a) (hδ : 0 < δ) : Sizes R Q l := by
  have h₁ (j) : 4*l+1 ≤ profile Q j := by
    have hh : (4:ℝ)*l+1 ≤ (profile Q j:ℝ) := by
      linarith only [hs j,(abs_lt.mp (h j).1).1,hδ]
    exact_mod_cast hh
  refine ⟨hd,fun i hi => he i (union_subset hr hq hi),?_,fun j => by have := h₁ j;omega,?_⟩
  · intro j
    have hh : 2*(profile Q j:ℝ) ≤ profile R j := by
      have : (0:ℝ) ≤ l := by positivity
      linarith only [this,hs j,(abs_lt.mp (h j).1).2,(abs_lt.mp (h j).2).1]
    exact_mod_cast hh
  intro j
  have := h₁ j
  unfold quota;split <;> omega

abbrev Checks (S : Finset (Slot N)) (J : Type) := Option ↥S ⊕ (Bool × (Fin 3 ⊕ J))

theorem thinning (hN : 0 < N) (hS : S.card ≤ N) (ha : 0 < a) (hb : 4*a ≤ 1)
    (hd : 0 < δ) (hA : A ⊆ S) (he : ∀ i ∈ A, eligible i)
    (C : J → Finset (Slot N)) (hp : abundantPaths A S M)
    (hs : ∀ j, 3*δ + 4*l + 1 ≤ (profile A j:ℝ)*a)
    (hm : 5*(l:ℝ) + δ ≤ (M:ℝ)*a^5)
    (hl : 44*ε*N ≤ 5*l)
    (hprob : (Fintype.card (Checks S J):ℝ)*errorProb N δ < 1) :
    ∃ Q ⊆ A, ∃ R ⊆ A, Sizes R Q l ∧ measured A Q R a δ ∧ controlled C A Q R a δ ∧
      Placement.Supply Q (S \ Q) l ε := by
  let p := thinningLaw a ha.le hb
  choose W hw hn hf using fun i => pack_of_many (hp i) (fun _ h => fill_size h)
  let F : Fin 3 ⊕ J → Finset (Slot N) := Sum.elim (group A) (fun j => A ∩ C j)
  have hF : ∀ j, F j ⊆ A := by
    intro j;cases j
    · exact filter_subset _ _
    exact inter_subset_left
  let c : Checks S J → Hue := Sum.elim (fun _ => 0) (fun i => if i.1 then 1 else 0)
  let V : Checks S J → Finset (Finset (Slot N)) := Sum.elim W (fun i => singles (F i.2))
  have hv : ∀ i, Pack A (V i) := by
    intro i
    cases i with
    | inl j => exact hw j
    | inr z => exact pack_singles (hF z.2)
  obtain ⟨x,hx⟩ := thin_family p c V hv hN ((card_le_card hA).trans hS) hd hprob
  let Q := chosen A x 0
  let R := chosen A x 1
  have hq : Q ⊆ A := chosen_sub x 0
  have hr : R ⊆ A := chosen_sub x 1
  have hc (j : Fin 3 ⊕ J) :
      |((F j ∩ Q).card:ℝ) - (F j).card*a| < δ ∧
      |((F j ∩ R).card:ℝ) - (F j).card*(3*a)| < δ :=
    ⟨(hx (.inr (false,j))).singles_count,(hx (.inr (true,j))).singles_count⟩
  have hq' (j : Fin 3) : group A j ∩ Q = group Q j := by
    ext i;simp only [group,mem_inter,mem_filter];have := @hq i;tauto
  have hr' (j : Fin 3) : group A j ∩ R = group R j := by
    ext i;simp only [group,mem_inter,mem_filter];have := @hr i;tauto
  have hms : measured A Q R a δ := by
    intro j
    simpa [F,profile,hq',hr'] using hc (.inl j)
  have hmany (i) : many Q (5*l) (fill S i) := by
    have hi : close (W i) Q a δ := hx (.inl i)
    apply hi.many (hw i) (hf i) (fun _ hz => (fill_size (hf i _ hz)).2) ⟨ha.le,by linarith⟩
    rw [hn]
    push_cast
    exact hm
  refine ⟨Q,hq,R,hr,hms.sizes (chosen_disjoint x (by decide : (1:Hue) ≠ 0)) hr hq he hs hd,
    hms,fun j => hc (.inr j),?_,fun B _ hB => hmany none B hB⟩
  intro B _ hB i hi
  have hh : B.card < 5*l := by exact_mod_cast hB.trans_le hl
  exact hmany (some ⟨i,(mem_sdiff.mp hi).1⟩) B hh

end RandomTree.Reserve
