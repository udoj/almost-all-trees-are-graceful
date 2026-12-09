import Graceful.Forest
import Graceful.Reserve

/-! The initial construction on a uniformly chosen tree, with all choices
of the marked vertex and of the integer parameters. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function Filter
open scoped Classical Topology
variable {N k r s b K t : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N}

structure Layout (G : SimpleGraph (Fin N)) (z : Fin N) (k r s b K t : ℕ) where
  first : Start G z
  sites : Sites G z k r s
  cut : Cut sites
  free : Finset (Fin N)
  subset : free ⊆ sites.parents
  count : free.card = b
  forest : cut.Forest free K t

namespace Layout
variable (L : Layout G z k r s b K t)

theorem core_start : L.first.A ⊆ L.cut.C :=
  fun i hi => L.cut.root_ball ((L.first.near i hi).mono (by decide))

theorem distance (v) (hv : v ∈ L.forest.A) (i)
    (hi : i ∈ insert z (L.sites.stars ∪ L.free ∪ heavy G K)) :
    ¬ Near G 3 i v := fun h =>
  disjoint_left.mp L.forest.away hv (in_zone.mpr ⟨i,hi,h⟩)

theorem free_far (v) (hv : v ∈ L.forest.A) (i) (hi : i ∈ L.free) :
    ¬ Near G 3 i v := L.distance v hv i
  (mem_insert_of_mem (mem_union_left _ (mem_union_right _ hi)))

theorem star_far (v) (hv : v ∈ L.forest.A) (i) (hi : i ∈ L.sites.stars) :
    ¬ Near G 3 i v := L.distance v hv i
  (mem_insert_of_mem (mem_union_left _ (mem_union_left _ hi)))

end Layout

end RandomTree.Prune
