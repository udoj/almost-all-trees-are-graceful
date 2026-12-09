import Graceful.FreeResidues
import Graceful.Ends

noncomputable section
namespace RandomTree.Prune.Periodic
open Finset Function SimpleGraph Placement Colour
open scoped Classical
variable {N n k : ℕ} {p : Bool} {z : Fin N} {G : SimpleGraph (Fin N)}
    {H : Start G z} {Q : Finset (Fin N)}

structure Pairs (N : ℕ) (p : Bool) (k : ℕ) where
  x : Fin (k/840) → Fin N
  u : Fin (k/840) → Fin N
  hx : Injective x
  hu : Injective u
  left : ∀ t, FreeAt p false k (x t)
  right : ∀ t, FreeAt p true k (u t)
  gap : ∀ t, distLabel (x t) (u t) = N-1-k

theorem progression (p : Bool) (hk : 2000 ≤ k) (hm : 10*k ≤ N-1) : Nonempty (Pairs N p k) := by
  obtain ⟨a,ha,b,hb,hh⟩ := Pendant.Table.sums ⟨(k-4)%21,by omega⟩
  have ha' := (Pendant.Table.free_bounds false).2.2 a ha
  have hb' := (Pendant.Table.free_bounds true).2.2 b hb
  dsimp only at hh
  have hv : pad p false + pad p true = 4 := by cases p <;> rfl
  let l := fun t : Fin (k/840) => 21*(k/42+t.val) + a
  let r := fun t => k-4-l t
  let i := fun t => pad p false+l t
  have hl (t) : 9*k ≤ 20*i t ∧ 20*i t ≤ 11*k := by dsimp [i,l];omega
  let x := fun t => (⟨i t,by have := hl t;omega⟩ : Fin N)
  let u := fun t => (⟨N-1-k+i t,by have := hl t;omega⟩ : Fin N)
  have hi : Injective i := by
    intro t v he
    dsimp [i,l] at he
    exact Fin.ext (by omega)
  refine ⟨⟨x,u,fun _ _ he => hi (congrArg (@Fin.val N) he),
    fun _ _ he => hi (Nat.add_left_cancel (congrArg (@Fin.val N) he)),?_,?_,?_⟩⟩
  · intro t
    refine ⟨(hl t).1,(hl t).2,l t,rfl,?_⟩
    rw [show l t%21 = a by dsimp [l];omega]
    exact ha
  · intro t
    have hh' : offsetAt true (u t) = k-i t := by
      have := hl t
      simp only [offsetAt,if_true,u];omega
    have ht := hl t
    unfold FreeAt
    rw [hh']
    refine ⟨by omega,by omega,r t,?_,?_⟩
    · dsimp [r,i] at ht ⊢
      omega
    rw [show r t%21 = b by dsimp [r,l];omega]
    exact hb
  intro t
  dsimp [distLabel,x,u]
  omega

end RandomTree.Prune.Periodic
