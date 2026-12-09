import Graceful.Rooted

/-! Subtrees in the orientation toward z. Descendants may be counted
in an arbitrary subset, even when some of their ancestors are absent. -/
noncomputable section
namespace RandomTree.Prune.Rooted
open Finset SimpleGraph Function
open scoped Classical
variable {N : ℕ} {G : SimpleGraph (Fin N)} {z a b c : Fin N}
    (R : Rooted G z)

inductive Below (a : Fin N) : Fin N → Prop
  | here : Below a a
  | down {i j} : Below a i → j ≠ z → R.p j = i → Below a j

variable {R}

theorem Below.dep (h : R.Below a b) : rank G z a ≤ rank G z b := by
  induction h with
  | here => exact le_rfl
  | @down i j _ hn he ih =>
    have hd := R.decrease j hn
    rw [he] at hd
    exact ih.trans hd.le

theorem Below.all (R : Rooted G z) (i : Fin N) : R.Below z i := by
  by_contra h
  let A := univ.filter (fun v => ¬ R.Below z v)
  obtain ⟨j,hj,hm⟩ := exists_min_image A (rank G z) ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have h₁ := (mem_filter.mp hj).2
  have hn : j ≠ z := by rintro rfl;exact h₁ .here
  have hp : R.p j ∈ A := mem_filter.mpr ⟨mem_univ _,fun hh => h₁ (.down hh hn rfl)⟩
  exact not_le_of_gt (R.decrease j hn) (hm _ hp)

theorem Below.parent (h : R.Below a b) (hn : b ≠ a) : R.Below a (R.p b) := by
  cases h with
  | here => exact (hn rfl).elim
  | down hh _ he => rw [he];exact hh

theorem Below.child (h : R.Below a b) :
    b = a ∨ ∃ i, i ≠ z ∧ R.p i = a ∧ R.Below i b := by
  induction h with
  | here => exact Or.inl rfl
  | @down i j _ hn he ih =>
    right
    rcases ih with rfl|⟨k,hk,hp,h⟩
    · exact ⟨j,hn,he,.here⟩
    exact ⟨k,hk,hp,.down h hn he⟩

theorem Below.trans (h : R.Below a b) (h' : R.Below b c) : R.Below a c := by
  induction h' with
  | here => exact h
  | down _ hn he ih => exact .down ih hn he

theorem Below.boundary (h : R.Below a b) (he : G.Adj b c) (hc : ¬R.Below a c) :
    b = a ∧ c = R.p a := by
  rcases R.all he with hp|hp
  · have hh : b = a := by
      by_contra hn
      exact hc (hp ▸ h.parent hn)
    exact ⟨hh,by rwa [← hh,eq_comm]⟩
  have hn : c ≠ z := by
    rintro rfl
    exact he.ne (hp.symm.trans R.top)
  exact (hc (.down h hn hp)).elim

def branch (R : Rooted G z) (A : Finset (Fin N)) (a : Fin N) := A.filter (R.Below a)

end RandomTree.Prune.Rooted
