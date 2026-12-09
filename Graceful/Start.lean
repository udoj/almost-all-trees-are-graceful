import Graceful.Rooted

/-! The two initial labellings for the four largest differences. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function
open scoped Classical
variable {N : ℕ} {G : SimpleGraph (Fin N)} {z a b c d e : Fin N}

def used (A : Finset (Fin N)) (f : Fin N → Fin N) := A.image (fun v => (f v).val)
def lengths (G : SimpleGraph (Fin N)) (A : Finset (Fin N)) (f : Fin N → Fin N) :=
  (internal G A).image (partialLength f)

structure Valid (G : SimpleGraph (Fin N)) (A : Finset (Fin N)) (f : Fin N → Fin N) : Prop where
  inj : Set.InjOn f ↑A
  diff : Set.InjOn (partialLength f) ↑(internal G A)

def topFour (N : ℕ) : Finset ℕ := {N-1,N-2,N-3,N-4}
def slots (N p : ℕ) : Finset ℕ := {0,N-1,N-2,if p = 1 then 3 else 2,if p = 1 then 1 else N-3}

structure Start (G : SimpleGraph (Fin N)) (z : Fin N) where
  A : Finset (Fin N)
  f : Fin N → Fin N
  p : ℕ
  cases : p = 1 ∨ p = 2
  mark : z ∈ A
  zero : (f z).val = 0
  near : ∀ v ∈ A, Near G 2 z v
  count : A.card = 5
  ok : Valid G A f
  positions : used A f = slots N p
  edges : lengths G A f = topFour N

theorem other (h : 2 ≤ G.degree b) (z : Fin N) : ∃ d, G.Adj b d ∧ d ≠ z := by
  by_contra! hh
  have := h.trans (degree_le_of_closed (S:={z}) (fun i hi => mem_singleton.mpr (hh i hi)))
  simp at this

theorem in_lengths {A : Finset (Fin N)} {f : Fin N → Fin N} {k : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (he : G.Adj a b) (hd : distLabel (f a) (f b) = k) :
    k ∈ lengths G A f :=
  mem_image.mpr ⟨s(a,b),mem_inter.mpr ⟨mem_edgeFinset.mpr (G.mem_edgeSet.mpr he),
    mk_mem_sym2_iff.mpr ⟨ha,hb⟩⟩,hd⟩

theorem start_of_cover (ht : G.IsTree) (hn : 8 ≤ N) {p : ℕ} (hp : p = 1 ∨ p = 2)
    (A : Finset (Fin N)) (f : Fin N → Fin N) (hz : z ∈ A) (h0 : (f z).val = 0)
    (ha : ∀ v ∈ A, Near G 2 z v) (hc : A.card ≤ 5) (hu : used A f = slots N p)
    (hd : topFour N ⊆ lengths G A f) : Nonempty (Start G z) := by
  have h₁ : (used A f).card = 5 := by
    rw [hu]
    rcases hp with rfl|rfl <;> simp [slots,card_insert_of_not_mem,
      show N-1 ≠ N-2 by omega, show N-1 ≠ N-3 by omega,show N-2 ≠ N-3 by omega,
      show N-1 ≠ 2 by omega,show N-2 ≠ 2 by omega,show 2 ≠ N-3 by omega,
      show N-1 ≠ 3 by omega,show N-2 ≠ 3 by omega,show 3 ≠ N-3 by omega,
      show N-1 ≠ 1 by omega,show N-2 ≠ 1 by omega,show 0 ≠ N-1 by omega,
      show 0 ≠ N-2 by omega,show 0 ≠ N-3 by omega]
  have h₂ : (topFour N).card = 4 := by
    simp [topFour,card_insert_of_not_mem,show N-1 ≠ N-2 by omega,show N-1 ≠ N-3 by omega,
      show N-2 ≠ N-3 by omega,show N-1 ≠ N-4 by omega,show N-2 ≠ N-4 by omega,
      show N-3 ≠ N-4 by omega]
  have hu' : (used A f).card ≤ A.card := card_image_le
  have hc' : A.card = 5 := by omega
  have hi : Set.InjOn (fun i => (f i).val) ↑A := card_image_iff.mp (h₁.trans hc'.symm)
  obtain ⟨R⟩ := rooted ht z
  have hm := R.bound hz
  have hl : (lengths G A f).card ≤ (internal G A).card := card_image_le
  have hk := card_le_card hd
  have he : (lengths G A f).card = (internal G A).card := by omega
  exact ⟨⟨A,f,p,hp,hz,h0,ha,hc',⟨fun i h j h' e' => hi h h' (congrArg Fin.val e'),
    card_image_iff.mp he⟩,hu,(eq_of_subset_of_card_le hd (by omega)).symm⟩⟩

theorem small5 (a b c d e : Fin N) : ({a,b,c,d,e} : Finset _).card ≤ 5 := by
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  simp

end RandomTree.Prune
