import Graceful.Transfer
import Graceful.Tiling

/-! The five numerical roles of a path. A position and a length with the
same value are separate draws, while parents and other positions compete. -/
noncomputable section
namespace RandomTree.Placement
open Finset Function Colour
open scoped Classical
variable {N : ℕ}

abbrev Triple (N : ℕ) := Fin N × Fin N × Fin N
abbrev Draw (N : ℕ) := Bool × Fin N
abbrev Role := Fin 5

def length (u v : Fin N) : Fin N := ⟨distLabel u v,by unfold distLabel; omega⟩

def index (z : Triple N) : Role → Draw N
  | 0 => (false,z.1)
  | 1 => (false,z.2.1)
  | 2 => (false,z.2.2)
  | 3 => (true,length z.1 z.2.1)
  | 4 => (true,length z.2.1 z.2.2)

def free (r s : Role) (z : Triple N) :=
  if r ≠ 2 ∧ r ≠ 4 ∧ s ≠ 2 ∧ s ≠ 4 then z.2.2
  else if r ≠ 0 ∧ r ≠ 3 ∧ s ≠ 0 ∧ s ≠ 3 then z.1 else z.2.1

def code (r s : Role) (z : Triple N) : Fin N × Bool × Bool :=
  (free r s z, decide (z.1 ≤ z.2.1), decide (z.2.1 ≤ z.2.2))

theorem oriented {a b c d : Fin N} (h : length a b = length c d)
    (hs : decide (a ≤ b) = decide (c ≤ d)) :
    (a.val:ℤ)-b.val = (c.val:ℤ)-d.val := by
  have hh := congrArg Fin.val h
  simp only [length,distLabel] at hh
  have ht : a ≤ b ↔ c ≤ d := by simpa using hs
  omega

set_option maxHeartbeats 1200000 in
theorem decode {r s : Role} (hr : r ≠ s) (z w : Triple N)
    (h1 : index z r = index w r) (h2 : index z s = index w s)
    (h : code r s z = code r s w) : z = w := by
  obtain ⟨a,x,y⟩ := z
  obtain ⟨b,u,v⟩ := w
  simp only [code,Prod.mk.injEq] at h
  obtain ⟨h3,ha,hb⟩ := h
  fin_cases r <;> fin_cases s <;> simp [index,free] at hr h1 h2 h3
  all_goals
    first | have hx := oriented h1 ha | have hx := oriented h1 hb | skip
    first | have hy := oriented h2 ha | have hy := oriented h2 hb | skip
    simp only [Prod.mk.injEq]
    omega

def fibre (r s : Role) (i j : Draw N) :=
  univ.filter fun z : Triple N => index z r = i ∧ index z s = j

theorem pair_bound {r s : Role} (hr : r ≠ s) (i j : Draw N) :
    (fibre r s i j).card ≤ 4*N := by
  have hi : Set.InjOn (code (N:=N) r s) ↑(fibre r s i j) := by
    intro z hz w hw he
    obtain ⟨hu,hv⟩ := (mem_filter.mp hz).2
    obtain ⟨hs,ht⟩ := (mem_filter.mp hw).2
    exact decode hr z w (hu.trans hs.symm) (hv.trans ht.symm) he
  refine (card_le_card_of_injOn (code (N:=N) r s) (fun _ _ => mem_univ _) hi).trans ?_
  simp only [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  omega

def others (z : Triple N) (r : Role) := (univ.erase r).image (index z)

theorem shared_bound (r : Role) (i j : Draw N) :
    (univ.filter (fun z : Triple N => index z r = i ∧ j ∈ others z r)).card ≤ 16*N := by
  have hs : (univ.filter fun z : Triple N => index z r = i ∧ j ∈ others z r) ⊆
      (univ.erase r).biUnion fun s => fibre r s i j := by
    intro z hz
    obtain ⟨h,hu⟩ := (mem_filter.mp hz).2
    obtain ⟨s,hs,he⟩ := mem_image.mp hu
    exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨mem_univ _,h,he⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  have ht := sum_le_card_nsmul (univ.erase r) (fun s => (fibre r s i j).card) (4*N)
    (fun s hs => pair_bound (mem_erase.mp hs).1.symm i j)
  rw [card_erase_of_mem (mem_univ r),card_univ] at ht
  simp only [Role,Fintype.card_fin,smul_eq_mul] at ht
  exact ht.trans (by omega)

end RandomTree.Placement
