import Graceful.Prefix
import Graceful.Marked
import Mathlib.Logic.Equiv.Fintype

/-! The prescribed interval and the first matching use the same core. -/
noncomputable section
namespace RandomTree.Prune
open Finset Function SimpleGraph Placement Colour
open scoped Classical
variable {N n k K r s b t d : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N}
    {L : Layout G z k r s b K t} {E J : Type}

structure FixedPart (L : Layout G z k r s b K t) (n : ℕ) where
  Q : Finset (Fin N)
  sub : Q ⊆ L.sites.stars
  count : Q.card = 28*n
  initial : Prefix L.first Q n

theorem fixed_part (L : Layout G z k r s b K t) (ht : G.IsTree)
    (hn : 0 < n) (hm : 128*n+100 ≤ N) (hs : 28*n ≤ s) : Nonempty (FixedPart L n) := by
  obtain ⟨Q,hQ,hc⟩ := exists_subset_card_eq (hs.trans L.sites.scount.ge)
  obtain ⟨P⟩ := Periodic.prefix_at ht L.first
    (L.sites.separated.mono (hQ.trans subset_union_right)) (fun i hi => L.sites.high i (hQ hi))
    hn hm hc.ge
  exact ⟨⟨Q,hQ,hc,P⟩⟩

namespace FixedPart
variable (W : FixedPart L n)

def available := L.forest.A ∪ zone G 1 (L.sites.stars \ W.Q)

theorem inside : W.initial.X.A ⊆ L.cut.C := by
  apply W.initial.inside.trans
  refine union_subset L.core_start ?_
  intro v hv
  obtain ⟨i,hi,hh⟩ := in_zone.mp hv
  exact L.cut.star_ball (W.sub hi) (hh.mono (by decide))

theorem active : W.initial.X.A ⊆ L.active := by
  apply W.initial.inside.trans
  refine union_subset_union subset_union_left ?_
  intro v hv
  obtain ⟨i,hi,hh⟩ := in_zone.mp hv
  exact in_zone.mpr ⟨i,W.sub hi,hh⟩

theorem available_active : W.available ⊆ L.active := by
  refine union_subset_union subset_union_right ?_
  intro v hv
  obtain ⟨i,hi,hh⟩ := in_zone.mp hv
  exact in_zone.mpr ⟨i,(mem_sdiff.mp hi).1,hh.incr⟩

theorem apart (v) (hv : v ∈ W.initial.X.A) (j) (hj : j ∈ W.available) : ¬ Near G 1 v j := by
  intro h
  rcases mem_union.mp (W.initial.inside hv) with hi|hi
  · have hh := (L.first.near v hi).trans h
    rcases mem_union.mp hj with hj|hj
    · exact L.distance j hj z (mem_insert_self _ _) hh
    obtain ⟨a,ha,ha'⟩ := in_zone.mp hj
    exact L.sites.separated.away a (mem_union_right _ (mem_sdiff.mp ha).1)
      ((hh.trans ha'.symm).mono (by decide))
  obtain ⟨i,hi,hi'⟩ := in_zone.mp hi
  have hh := hi'.trans h
  rcases mem_union.mp hj with hj|hj
  · exact L.star_far j hj i (W.sub hi) hh
  obtain ⟨a,ha,ha'⟩ := in_zone.mp hj
  have he := L.sites.separated.apart i (mem_union_right _ (W.sub hi)) a
    (mem_union_right _ (mem_sdiff.mp ha).1) ((hh.trans ha'.symm).mono (by decide))
  exact (mem_sdiff.mp ha).2 (he ▸ hi)

def attach (C : Catalogue L E) (hv : ∀ e, (C.X e).A ⊆ W.available)
    (hp : ∀ e, Disjoint W.initial.X.pos (C.X e).pos)
    (hd : ∀ e, ∀ m ∈ (C.X e).dif, m < N-(4+28*n)) : Initial C where
  X := W.initial.X
  marked := W.initial.contains
  agrees := W.initial.extendsStart
  inside := W.inside
  active := W.active
  other e := (hv e).trans W.available_active
  apart e := by
    refine ⟨disjoint_left.mpr (fun i hi hj => W.apart _ hi _ (hv e hj) (Near.refl _)),
      fun i hi j hj he => W.apart _ hi _ (hv e hj) ((Near.refl _).append he),hp e,?_⟩
    rw [W.initial.interval]
    exact disjoint_left.mpr fun m hm hj => not_lt_of_ge (mem_Icc.mp hm).1 (hd e m hj)
  extreme := W.initial.extreme
  high := W.initial.high

end FixedPart
end RandomTree.Prune
