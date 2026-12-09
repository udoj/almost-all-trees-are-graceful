import Graceful.LocalLoads

/-! A count restricted to the labels near the ends of the interval. -/
noncomputable section
namespace RandomTree.Placement
open Finset Function Colour
open scoped Classical
variable {N : ℕ}

def nearEnds (N r : ℕ) := univ.filter (fun i : Fin N => min i.val (N-1-i.val) ≤ r)

theorem nearEnds_size (N r : ℕ) : (nearEnds N r).card ≤ 2*(r+1) := by
  let enc := fun i : Fin N => (decide (i.val ≤ N-1-i.val), min i.val (N-1-i.val))
  have hin : Set.InjOn enc ↑(nearEnds N r) := by
    intro i hi j hj he
    obtain ⟨_,hi⟩ := mem_filter.mp hi
    obtain ⟨_,hj⟩ := mem_filter.mp hj
    simp only [enc,Prod.mk.injEq,decide_eq_decide] at he
    omega
  have ht (i) (hi : i ∈ nearEnds N r) : enc i ∈ (univ : Finset Bool) ×ˢ range (r+1) :=
    mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)⟩
  refine (card_le_card_of_injOn enc ht hin).trans ?_
  simp

def withinEnds (A : Finset (Fin N)) (z : Triple N) :=
  z.1 ∈ A ∧ z.2.1 ∈ A ∧ z.2.2 ∈ A

theorem pair_local {r s : Role} (hr : r ≠ s) (i j : Draw N) (A : Finset (Fin N)) :
    ((fibre r s i j).filter (withinEnds A)).card ≤ 4*A.card := by
  have hi : Set.InjOn (code (N:=N) r s) ↑((fibre r s i j).filter (withinEnds A)) := by
    intro z hz w hw he
    obtain ⟨hu,hv⟩ := (mem_filter.mp (mem_filter.mp hz).1).2
    obtain ⟨hs,ht⟩ := (mem_filter.mp (mem_filter.mp hw).1).2
    exact decode hr z w (hu.trans hs.symm) (hv.trans ht.symm) he
  have ht (z) (hz : z ∈ (fibre r s i j).filter (withinEnds A)) :
      code r s z ∈ A ×ˢ (univ : Finset (Bool × Bool)) := by
    obtain ⟨ha,hx,hy⟩ := (mem_filter.mp hz).2
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    change free r s z ∈ A
    unfold free
    split
    · exact hy
    split <;> assumption
  refine (card_le_card_of_injOn (code r s) ht hi).trans ?_
  simp only [card_product,card_univ,Fintype.card_prod,Fintype.card_bool]
  omega

theorem shared_local (r : Role) (i j : Draw N) (A : Finset (Fin N)) :
    (univ.filter (fun z : Triple N =>
      index z r = i ∧ j ∈ others z r ∧ withinEnds A z)).card ≤ 16*A.card := by
  let T := fun s => (fibre r s i j).filter (withinEnds A)
  have hs : (univ.filter fun z : Triple N =>
      index z r = i ∧ j ∈ others z r ∧ withinEnds A z) ⊆ (univ.erase r).biUnion T := by
    intro z hz
    obtain ⟨h,hu,ha⟩ := (mem_filter.mp hz).2
    obtain ⟨s,hs,he⟩ := mem_image.mp hu
    exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h,he⟩,ha⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  have ht := sum_le_card_nsmul (univ.erase r) (fun s => (T s).card) (4*A.card)
    (fun s hs => pair_local (mem_erase.mp hs).1.symm i j A)
  rw [card_erase_of_mem (mem_univ r),card_univ] at ht
  simp only [Role,Fintype.card_fin,smul_eq_mul] at ht
  exact ht.trans (by omega)

end RandomTree.Placement
