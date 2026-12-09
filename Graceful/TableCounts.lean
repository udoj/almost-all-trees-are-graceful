import Graceful.PlaceStars
import Graceful.PendantChecks

/-! Connect the row-by-row arithmetic checks to the actual finite
index set of the edges to be placed. -/
noncomputable section
namespace RandomTree.Prune.Periodic
open Finset Function Pendant.Table
open scoped Classical
abbrev Entry (n : ℕ) := Fin n × Col
abbrev EndSlot := Pendant.Table.Slot
variable {n : ℕ}

def hub (i : Entry n) := centre i.1.val i.2
def endpt (i : Entry n) := tip i.1.val i.2
def offset (i : Entry n) := 4 + 28*i.1.val + i.2.val

theorem offset_bounds (i : Entry n) : 4 ≤ offset i ∧ offset i < 4+28*n := by
  unfold offset;omega

theorem offset_inj : Injective (offset (n:=n)) := by
  intro i j h
  obtain ⟨ha,hb⟩ := unique_offset _ _ _ _ h
  exact Prod.ext (Fin.ext ha) hb

theorem end_inj : Injective (endpt (n:=n)) := by
  intro i j h
  obtain ⟨ha,hb⟩ := distinct_tips _ _ _ _ h
  exact Prod.ext (Fin.ext ha) hb

theorem capacity (n : ℕ) (u : EndSlot) :
    (univ.filter fun i : Entry n => hub i = u).card ≤ 8 := by
  apply le_trans _ (show (univ : Finset (Fin 8)).card ≤ 8 by simp)
  apply card_le_card_of_injOn (fun i : Entry n => number (later i.1.val) i.2)
  · exact fun _ _ => mem_univ _
  intro i hi j hj he
  obtain ⟨hb,hc⟩ := centre_inj ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) he
  exact Prod.ext (Fin.ext hb) hc

def first (hn : 0 < n) : Entry n := (⟨0,hn⟩,0)

theorem exception (hn : 0 < n) :
    ∃ b : Entry n, first hn ≠ b ∧ endpt (first hn) = hub b ∧
      ∀ i j : Entry n, endpt i = hub j → i = first hn ∧ j = b := by
  let b : Entry n := (⟨0,hn⟩,2)
  have hb : hub b = H 0 := (unique_extension _ _).mpr ⟨rfl,rfl⟩
  refine ⟨b,fun h => (by decide : (0:Col) ≠ 2) (congrArg Prod.snd h),first_tip.trans hb.symm,?_⟩
  intro i j he
  obtain ⟨hj,hi,hh⟩ := overlap i.1 j.1 i.2 j.2 he
  obtain ⟨hk,hr⟩ := (unique_extension _ _).mp (he.symm.trans hh)
  exact ⟨Prod.ext (Fin.ext hj) (Fin.ext hi),Prod.ext (Fin.ext hk) hr⟩

end RandomTree.Prune.Periodic
