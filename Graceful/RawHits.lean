import Graceful.JointSupport

noncomputable section
namespace RandomTree.Joint
open Finset Function Screen Placement Slot
open scoped Classical
variable {K M i w j : ℕ} {e : ℝ} {t o : Bool}

open Face
variable {N : ℕ}

def label (r : Face) (u : Fin N) (z : Triple N) := hit (pick r z) u
def edges (d : ℕ) (z : Triple N) := hit (distLabel z.2.1 z.1) d + hit (distLabel z.2.1 z.2.2) d

variable (a : Params K M e)
include a

theorem Params.raw_sum (u : Slot (K+M+1)) :
    raw (joint K M e) u = ∑ z, joint K M e z *
      ∑ r, (if entry z r = u then (1:ℝ) else 0) := by
  apply sum_congr rfl
  intro z _
  split
  · rfl
  next h =>
    have hz : joint K M e z = 0 := by
      by_contra hn
      exact h ((cube_iff z).mp (a.support z hn)).1
    simp [hz]

theorem Params.parent_eq (u : Fin (K+M+1)) :
    raw (joint K M e) (parent u) = total K M e (label A u) := by
  rw [a.raw_sum,← evaluate]
  refine sum_congr rfl fun z _ => ?_
  simp only [Role,Fin.sum_univ_succ]
  simp [entry,label,pick,hit]

theorem Params.pos_eq (u : Fin (K+M+1)) :
    raw (joint K M e) (Slot.pos u) = total K M e (label X u) + total K M e (label Y u) := by
  rw [a.raw_sum,← evaluate,← evaluate,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  simp only [Role,Fin.sum_univ_succ]
  simp [entry,label,pick,hit,mul_add]

theorem Params.diff_eq (d : ℕ) :
    raw (joint K M e) (diff d) = total K M e (edges d) := by
  rw [a.raw_sum,← evaluate]
  refine sum_congr rfl fun z _ => ?_
  simp only [Role,Fin.sum_univ_succ]
  simp [entry,edges,hit,flip_dist z.1 z.2.1]

end RandomTree.Joint

