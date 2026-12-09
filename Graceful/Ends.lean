import Graceful.FixedSlot

/-! For a fixed unused length d there are N-d candidate pairs.
Only deletions in the two end intervals can destroy one. -/
noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Slot Colour Real Filter
open scoped Classical Topology
variable {N d : ℕ} {p : Law Hue} {δ : ℝ}

def low (d : ℕ) (i : Fin (N-d)) : Fin N := ⟨i.val,by omega⟩
def high (d : ℕ) (i : Fin (N-d)) : Fin N := ⟨i.val+d,by omega⟩

theorem low_inj : Injective (low (N:=N) d) :=
  fun _ _ he => Fin.ext (congrArg (@Fin.val N) he)

theorem high_inj : Injective (high (N:=N) d) :=
  fun _ _ he => Fin.ext (Nat.add_right_cancel (congrArg Fin.val he))

def ends (N d : ℕ) : Test (Draw N) Hue (Fin (N-d)) where
  slots i := {(false,low d i),(false,high d i)}
  want _ _ := 1
  weight _ := 1

theorem at_most_one {I J : Type} [Fintype I] {f : I → J} (hi : Injective f) (j : J) :
    (univ.filter (fun i => f i = j)).card ≤ 1 :=
  card_le_one.mpr fun _ hm _ hn => hi ((mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm)

theorem ends_exposure (v : Draw N) : exposure (ends N d) v ≤ 2 := by
  let a := fun i : Fin (N-d) => (false,low d i)
  let b := fun i : Fin (N-d) => (false,high d i)
  have ha : Injective a := fun _ _ he => low_inj (congrArg Prod.snd he)
  have hb : Injective b := fun _ _ he => high_inj (congrArg Prod.snd he)
  simp only [exposure,ends,abs_one,sum_boole]
  have ht : (univ.filter fun i => v ∈ ({a i,b i} : Finset (Draw N))).card ≤ 2 := by
    apply le_trans _ ((card_union_le _ _).trans (Nat.add_le_add (at_most_one ha v) (at_most_one hb v)))
    apply card_le_card
    intro i hi
    simpa [eq_comm] using hi
  exact_mod_cast ht

theorem ends_mean (p : Law Hue) :
    (p.mass 1)^2*((N-d:ℕ):ℝ) ≤ forecast (fun _ => p) (ends N d) := by
  have hp : p.mass 1 ≤ 1 := (single_le_sum (f:=p.mass) (fun i _ => p.pos i)
    (mem_univ 1)).trans p.total.le
  rw [show (p.mass 1)^2*((N-d:ℕ):ℝ) = ∑ _ : Fin (N-d), (p.mass 1)^2 by simp [mul_comm]]
  apply sum_le_sum
  intro i _
  simp only [ends,one_mul,prod_const]
  apply pow_le_pow_of_le_one (p.pos 1) hp
  exact (card_insert_le _ _).trans (by simp)

def pairsOK (p : Law Hue) (δ : ℝ) (y : Draw N → Hue) :=
  ∀ d < N, (p.mass 1)^2*((N-d:ℕ):ℝ) < Colour.score (ends N d) y + δ

theorem pairs_bound (p : Law Hue) (hn : 0 < N) (hδ : 0 < δ) :
    prob (product fun _ : Draw N => p) (fun y => ¬ pairsOK p δ y) ≤
    N*2*exp (-(δ^2)/(16*N)) := by
  let P := product fun _ : Draw N => p
  let bad := fun (d : Fin N) (y : Draw N → Hue) =>
    ¬ (p.mass 1)^2*((N-d.val:ℕ):ℝ) < Colour.score (ends N d.val) y + δ
  have hb (d : Fin N) : prob P (bad d) ≤ 2*exp (-(δ^2)/(16*N)) := by
    have hN : (0:ℝ) < N := by exact_mod_cast hn
    have h₁ : (Fintype.card (Draw N):ℝ) ≤ 2*N := by simp [Draw]
    have h₂ (_ : Unit) (i : Draw N) : exposure (ends N d.val) i ≤ (2*(2*N:ℝ))/(2*N) := by
      rw [mul_div_cancel_right₀ _ (by positivity)]
      exact ends_exposure i
    have ht := Restricted.failure_tests (fun _ => p) (fun _ : Unit => ends N d.val)
      (by positivity) h₁ (by positivity) h₂ hδ
    have he : -(δ^2)*(2*N)/(2*(2*(2*N))^2) = -(δ^2)/(16*N) := by field_simp;ring
    rw [he,Fintype.card_unit,Nat.cast_one,one_mul] at ht
    refine le_trans ?_ ht
    unfold prob
    apply mono
    intro y
    split
    next h =>
      have hg : ¬ Accurate (fun _ => p) (fun _ : Unit => ends N d.val) (fun _ => δ) y := by
        intro hu
        apply h
        have hv := (abs_lt.mp (hu ())).1
        dsimp only at hv
        linarith only [hv,ends_mean (N:=N) (d:=d.val) p]
      rw [if_pos hg]
    split <;> norm_num
  apply (union_bound P _ bad (by
    intro y hy
    unfold pairsOK at hy
    push_neg at hy
    obtain ⟨d,hd,hh⟩ := hy
    exact ⟨⟨d,hd⟩,not_lt.mpr hh⟩)).trans
  apply (sum_le_sum (fun d _ => hb d)).trans
  simp [mul_assoc]

def atEnd (d : ℕ) : Slot N → Prop
  | pos i => i.val < N-d ∨ d ≤ i.val
  | _ => False

theorem avoid_two {I V : Type} [Fintype I] [DecidableEq V]
    (f g : I → V) (hf : Injective f) (hg : Injective g) (B : Finset V) :
    (univ.filter fun i => f i ∈ B ∨ g i ∈ B).card ≤ 2*B.card := by
  have hi : (univ.filter fun i => f i ∈ B).card ≤ B.card := by
    rw [← card_image_of_injective _ hf]
    exact card_le_card (image_subset_iff.mpr fun _ h => (mem_filter.mp h).2)
  have hj : (univ.filter fun i => g i ∈ B).card ≤ B.card := by
    rw [← card_image_of_injective _ hg]
    exact card_le_card (image_subset_iff.mpr fun _ h => (mem_filter.mp h).2)
  rw [filter_or,two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add hi hj)

theorem pair_survives {y : Draw N → Hue} {B : Finset (Slot N)}
    (h : 2*(B.card:ℝ) < Colour.score (ends N d) y) :
    ∃ x u : Fin N, distLabel x u = d ∧ atEnd d (pos x) ∧ atEnd d (pos u) ∧
      y (false,x) = 1 ∧ y (false,u) = 1 ∧ pos x ∉ B ∧ pos u ∉ B := by
  let a := fun i : Fin (N-d) => pos (low d i)
  let b := fun i : Fin (N-d) => pos (high d i)
  have ha : Injective a := fun _ _ he => low_inj (Slot.pos.inj he)
  have hb : Injective b := fun _ _ he => high_inj (Slot.pos.inj he)
  let S := univ.filter fun i => a i ∈ B ∨ b i ∈ B
  have hs : S.card ≤ 2*B.card := avoid_two a b ha hb B
  by_contra hh
  have he : Colour.score (ends N d) y ≤ (S.card:ℝ) := by
    rw [show (S.card:ℝ) = ∑ i : Fin (N-d), if i ∈ S then (1:ℝ) else 0 by simp]
    apply sum_le_sum
    intro i _
    simp only [ends,hit,one_mul]
    split
    next ht =>
      have hv : i ∈ S := by
        by_contra h'
        apply hh
        have he : a i ∉ B ∧ b i ∉ B := not_or.mp fun hx => h' (mem_filter.mpr ⟨mem_univ _,hx⟩)
        exact ⟨low d i,high d i,by dsimp [distLabel,low,high];omega,
          Or.inl i.isLt,Or.inr (by dsimp [high];omega),ht _ (mem_insert_self _ _),
          ht _ (mem_insert_of_mem (mem_singleton_self _)),he⟩
      simp [hv]
    split <;> norm_num
  exact not_le_of_gt h (he.trans (by exact_mod_cast hs))

end RandomTree.Reserve
