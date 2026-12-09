import Graceful.Selection

noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function
open scoped Classical
variable {N k r s : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N}
    {S : Sites G z k r s}

structure Cut (S : Sites G z k r s) where
  x : Fin N → Fin N
  y : Fin N → Fin N
  first : ∀ i ∈ S.parents, G.Adj i (x i)
  last : ∀ i ∈ S.parents, G.Adj (x i) (y i)
  ne : ∀ i ∈ S.parents, i ≠ y i
  middle : ∀ i ∈ S.parents, G.degree (x i) = 2
  leaf : ∀ i ∈ S.parents, G.degree (y i) = 1

theorem Sites.cut (S : Sites G z k r s) : Nonempty (Cut S) := by
  haveI : Nonempty (Fin N) := ⟨z⟩
  have h (i) (hi : i ∈ S.parents) : ∃ x y, G.Adj i x ∧ G.Adj x y ∧ i ≠ y ∧
      G.degree x = 2 ∧ G.degree y = 1 := S.paths i hi
  choose! x y hx hy hn hm hl using h
  exact ⟨⟨x,y,hx,hy,hn,hm,hl⟩⟩

namespace Cut
variable (D : Cut S)
def removed := S.parents.image D.x ∪ S.parents.image D.y
def C := univ \ D.removed

theorem path_dist {i} (hi : i ∈ S.parents) :
    Near G 2 i (D.x i) ∧ Near G 2 i (D.y i) :=
  ⟨(Near.refl _).append (D.first i hi),
    ((Near.refl _).append (D.first i hi)).append (D.last i hi)⟩

theorem common_root {i j v} (hi : i ∈ S.parents) (hj : j ∈ S.parents)
    (hv : Near G 2 i v) (hw : Near G 2 j v) : i = j :=
  S.separated.apart i (mem_union_left _ hi) j (mem_union_left _ hj)
    ((hv.trans hw.symm).mono (by decide))

theorem x_inj : Set.InjOn D.x ↑S.parents := by
  intro i hi j hj he
  apply common_root (S:=S) hi hj (D.path_dist hi).1
  rw [he]
  exact (D.path_dist hj).1

theorem y_inj : Set.InjOn D.y ↑S.parents := by
  intro i hi j hj he
  apply common_root (S:=S) hi hj (D.path_dist hi).2
  rw [he]
  exact (D.path_dist hj).2

theorem apart : Disjoint (S.parents.image D.x) (S.parents.image D.y) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,he⟩ := mem_image.mp hj
  have h := D.leaf b hb
  rw [he,D.middle a ha] at h
  omega

theorem locate {v : Fin N} (hv : v ∈ D.removed) :
    ∃ i ∈ S.parents, Near G 2 i v ∧ i ≠ v := by
  rcases mem_union.mp hv with h|h <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  · exact ⟨i,hi,(D.path_dist hi).1,(D.first i hi).ne⟩
  exact ⟨i,hi,(D.path_dist hi).2,D.ne i hi⟩

theorem root_ball {v} (h : Near G 10 z v) : v ∈ D.C := by
  refine mem_sdiff.mpr ⟨mem_univ _,fun hv => ?_⟩
  obtain ⟨i,hi,hh,_⟩ := D.locate hv
  exact S.separated.away i (mem_union_left _ hi) (h.trans hh.symm)

theorem parent_mem : S.parents ⊆ D.C := by
  intro i hi
  refine mem_sdiff.mpr ⟨mem_univ _,fun hv => ?_⟩
  obtain ⟨j,hj,hh,hn⟩ := D.locate hv
  exact hn (common_root (S:=S) hj hi hh (Near.refl _))

theorem star_ball {i v} (hi : i ∈ S.stars) (h : Near G 10 i v) : v ∈ D.C := by
  refine mem_sdiff.mpr ⟨mem_univ _,fun hv => ?_⟩
  obtain ⟨j,hj,hh,_⟩ := D.locate hv
  have he := S.separated.apart _ (mem_union_right _ hi) _ (mem_union_left _ hj) (h.trans hh.symm)
  exact disjoint_left.mp S.apart hj (he ▸ hi)

theorem size : D.C.card + 2*r = N := by
  have hu := card_sdiff_add_card_eq_card (subset_univ D.removed)
  rw [removed,card_union_of_disjoint D.apart,card_image_of_injOn D.x_inj,
    card_image_of_injOn D.y_inj,S.pcount,card_univ,Fintype.card_fin] at hu
  rw [two_mul]
  exact hu

def core (f : Fin N → Fin N) (hz : (f z).val = 0) : Core G z where
  C := D.C
  I := S.parents
  x := D.x
  y := D.y
  f := f
  marked := D.root_ball (Near.refl _)
  zero := hz
  inside := D.parent_mem
  injX := D.x_inj
  injY := D.y_inj
  newX := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_union_left _ h')
  newY := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_union_right _ h')
  apart := D.apart
  first := D.first
  last := D.last

end Cut
end RandomTree.Prune
