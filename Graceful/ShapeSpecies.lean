import Graceful.RateLimits
noncomputable section
namespace RandomTree.Shapes
open Finset Filter
open scoped Classical Topology
/-- Rooted unordered trees. The children form a multiset with repetitions. -/
structure Species (T : Type) where
  kids : T ≃ Multiset T
  size : T → ℕ
  size_eq : ∀ x, size x = ((kids x).map size).sum + 1
  box : ℕ → Finset T
  mem_box : ∀ {x n}, x ∈ box n ↔ size x ≤ n

namespace Species
variable {T : Type} (S : Species T)
def level (n : ℕ) := (S.box n).filter fun x => S.size x = n
theorem mem_level {x : T} {n : ℕ} : x ∈ S.level n ↔ S.size x = n := by
  simp [level,S.mem_box];omega
theorem pos (x : T) : 0 < S.size x := by rw [S.size_eq];omega

def root (s : Multiset T) : T := S.kids.symm s
@[simp] theorem root_kids (x : T) : S.root (S.kids x) = x := S.kids.symm_apply_apply _
@[simp] theorem kids_root (s : Multiset T) : S.kids (S.root s) = s := S.kids.apply_symm_apply _
theorem root_size (s : Multiset T) : S.size (S.root s) = (s.map S.size).sum + 1 := by rw [S.size_eq,S.kids_root]
theorem smaller {x y : T} (h : y ∈ S.kids x) : S.size y < S.size x := by
  rw [S.size_eq x]
  exact Nat.lt_succ_of_le (Multiset.single_le_sum (fun a _ => Nat.zero_le a) (S.size y) (Multiset.mem_map_of_mem S.size h))
end Species
end RandomTree.Shapes
