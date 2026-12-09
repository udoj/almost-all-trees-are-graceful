import Graceful.Uniform

/-!
Exact completion on the original tree. Positions and differences belong to different
sets. Coverage suffices, since surjectivity forces both labellings to be bijective.
-/
noncomputable section
namespace RandomTree
open Finset SimpleGraph Function
open scoped Classical
variable {N : ℕ}
def distLabel (i j : Fin N) := ((i.val:ℤ) - j.val).natAbs
def partialLength (g : Fin N → Fin N) : Sym2 (Fin N) → ℕ :=
  Sym2.lift ⟨fun i j => distLabel (g i) (g j), fun i j => by dsimp [distLabel];omega⟩

structure Core (G : SimpleGraph (Fin N)) (z : Fin N) where
  C : Finset (Fin N)
  I : Finset (Fin N)
  x : Fin N → Fin N
  y : Fin N → Fin N
  f : Fin N → Fin N
  marked : z ∈ C
  zero : (f z).val = 0
  inside : I ⊆ C
  injX : Set.InjOn x ↑I
  injY : Set.InjOn y ↑I
  newX : Disjoint C (I.image x)
  newY : Disjoint C (I.image y)
  apart : Disjoint (I.image x) (I.image y)
  first : ∀ i ∈ I, G.Adj i (x i)
  last : ∀ i ∈ I, G.Adj (x i) (y i)

variable {G : SimpleGraph (Fin N)} {z : Fin N}
namespace Core
variable (L : Core G z)

def A := L.I.image L.f
def P := univ \ L.C.image L.f
def E := G.edgeFinset ∩ L.C.sym2
def D := Icc 1 (N-1) \ L.E.image (partialLength L.f)

theorem disjoint : Disjoint L.A L.P := by
  apply disjoint_left.mpr
  intro a ha hb
  exact (mem_sdiff.mp hb).2 (image_subset_image L.inside ha)

theorem balanced (hf : Set.InjOn L.f ↑L.C)
    (hg : Set.InjOn (partialLength L.f) ↑L.E)
    (hs : L.E.image (partialLength L.f) ⊆ Icc 1 (N-1))
    (hv : L.C.card + 2*L.I.card = N)
    (he : L.E.card + 2*L.I.card = N-1) :
    L.P.card = 2*L.A.card ∧ L.D.card = 2*L.A.card := by
  have ha : L.A.card = L.I.card :=
    card_image_of_injOn (hf.mono (by exact_mod_cast L.inside))
  have hp := card_sdiff_add_card_eq_card (subset_univ (L.C.image L.f))
  have hd := card_sdiff_add_card_eq_card hs
  rw [card_image_of_injOn hf,card_univ,Fintype.card_fin] at hp
  rw [card_image_of_injOn hg,Nat.card_Icc] at hd
  rw [ha,P,D]
  omega

end Core

def Covers (A P : Finset (Fin N)) (D : Finset ℕ) : Prop :=
  ∃ X Y : Fin N → Fin N,
    P ⊆ A.image X ∪ A.image Y ∧
    D ⊆ A.image (fun a => distLabel a (X a)) ∪
        A.image (fun a => distLabel (X a) (Y a))

private def patch {V : Type} (I : Finset V) (x g f : V → V) (u : V) : V :=
  if h : ∃ i ∈ I, x i = u then g (Classical.choose h) else f u
private theorem patch_at {V : Type} {I : Finset V} {x : V → V} (hx : Set.InjOn x ↑I)
    {i : V} (hi : i ∈ I) (g f : V → V) : patch I x g f (x i) = g i := by
  have he : ∃ j ∈ I, x j = x i := ⟨i,hi,rfl⟩
  rw [patch,dif_pos he]
  exact congrArg g (hx (Classical.choose_spec he).1 hi (Classical.choose_spec he).2)
private theorem patch_off {V : Type} [DecidableEq V] {I : Finset V} {x : V → V}
    {i : V} (hi : i ∉ I.image x) (g f : V → V) : patch I x g f i = f i := by
  rw [patch,dif_neg (mt mem_image.mpr hi)]

theorem Core.realize (L : Core G z) (X Y : Fin N → Fin N)
    (h : L.P ⊆ L.A.image X ∪ L.A.image Y) :
    ∃ f : Equiv.Perm (Fin N), (∀ i ∈ L.C, f i = L.f i) ∧
      (∀ i ∈ L.I, f (L.x i) = X (L.f i)) ∧
      (∀ i ∈ L.I, f (L.y i) = Y (L.f i)) := by
  let g := patch L.I L.y (Y ∘ L.f) (patch L.I L.x (X ∘ L.f) L.f)
  have hc (i) (hi : i ∈ L.C) : g i = L.f i := by
    unfold g
    rw [patch_off (disjoint_left.mp L.newY hi),patch_off (disjoint_left.mp L.newX hi)]
  have hx (i) (hi : i ∈ L.I) : g (L.x i) = X (L.f i) := by
    unfold g
    rw [patch_off (disjoint_left.mp L.apart (mem_image_of_mem _ hi)),patch_at L.injX hi]
    rfl
  have hy (i) (hi : i ∈ L.I) : g (L.y i) = Y (L.f i) := patch_at L.injY hi _ _
  have hs : Surjective g := by
    intro a
    by_cases hh : a ∈ L.C.image L.f
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
      exact ⟨i,hc i hi⟩
    rcases mem_union.mp (h (mem_sdiff.mpr ⟨mem_univ a,hh⟩)) with h'|h'
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact ⟨L.x i,hx i hi⟩
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact ⟨L.y i,hy i hi⟩
  exact ⟨Equiv.ofBijective g (Finite.surjective_iff_bijective.mp hs),hc,hx,hy⟩

theorem Core.finish (L : Core G z) (ht : G.IsTree) (h : Covers L.A L.P L.D) :
    ∃ f : Equiv.Perm (Fin N), (∀ i ∈ L.C, f i = L.f i) ∧ (f z).val = 0 ∧
      G.edgeFinset.image (lengthOf f) = Icc 1 (N-1) := by
  obtain ⟨X,Y,hp,hd⟩ := h
  obtain ⟨f,hc,hx,hy⟩ := L.realize X Y hp
  refine ⟨f,hc,by rw [hc z L.marked,L.zero],?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro d he
    by_cases hh : d ∈ L.E.image (partialLength L.f)
    · obtain ⟨e,he',rfl⟩ := mem_image.mp hh
      refine mem_image.mpr ⟨e,(mem_inter.mp he').1,?_⟩
      have hh' := (mem_inter.mp he').2
      clear he'
      revert hh'
      induction e using Sym2.inductionOn with
      | _ i j =>
        intro h'
        obtain ⟨hi,hj⟩ := mk_mem_sym2_iff.mp h'
        change distLabel (f i) (f j) = distLabel (L.f i) (L.f j)
        rw [hc i hi,hc j hj]
    rcases mem_union.mp (hd (mem_sdiff.mpr ⟨he,hh⟩)) with h'|h'
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      refine mem_image.mpr ⟨s(i,L.x i),mem_edgeFinset.mpr ((G.mem_edgeSet).mpr (L.first i hi)),?_⟩
      change distLabel (f i) (f (L.x i)) = _
      rw [hc i (L.inside hi),hx i hi]
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      refine mem_image.mpr ⟨s(L.x i,L.y i),mem_edgeFinset.mpr ((G.mem_edgeSet).mpr (L.last i hi)),?_⟩
      change distLabel (f (L.x i)) (f (L.y i)) = _
      rw [hx i hi,hy i hi]
  apply card_image_le.trans
  have hsize := ht.card_edgeFinset
  rw [Fintype.card_fin] at hsize
  rw [Nat.card_Icc]
  omega

end RandomTree
