import Graceful.Prefix

/-! Missing lengths above the cutoff can be placed using unused
labels between 45 and 55 per cent of their offset on either side. -/
noncomputable section
namespace RandomTree.Prune.Periodic
open Finset Function SimpleGraph Pendant.Table
open scoped Classical
variable {N n k : ℕ} {p s : Bool} {z : Fin N} {G : SimpleGraph (Fin N)}
    {H : Start G z} {Q : Finset (Fin N)}

def pad (p s : Bool) : ℕ := if p then (if s then 3 else 1) else 2

theorem pad_shift (p s : Bool) : (pad p s:ℤ) = Pendant.Table.shift p s := by cases p <;> cases s <;> rfl

theorem pad_le (p s : Bool) : pad p s ≤ 3 := by cases p <;> cases s <;> decide

theorem free_not_tip {u j : ℕ} {i : Col} (hf : u%21 ∈ free s) (hu : 21 ≤ u) :
    tip j i ≠ (s,(u:ℤ)) := by
  intro he
  have hl := Pendant.Table.slots j i
  rw [he] at hl
  simp only at hl
  have hj : later j = true := by simp [later];omega
  have hv := (free_exact s ⟨u%21,by omega⟩).mp hf i
  apply hv
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [tip,hj] at h₁ h₂
  exact Prod.ext h₁ (by dsimp only;omega)

def offsetAt (s : Bool) (x : Fin N) := if s then N-1-x.val else x.val

theorem eq_slot {x : Fin N} {b : EndSlot} {u : ℕ} (hm : 128*n+100 ≤ N)
    (hb : Inside n b) (he : x = value z p b) (ht : 4*offsetAt s x < N)
    (h₀ : offsetAt s x = pad p s + u) : b = (s,(u:ℤ)) := by
  have hv := as_int z p hm hb
  rw [← he] at hv
  have hh := pad_le p b.1
  unfold Inside at hb
  simp only [label,← pad_shift] at hv
  rcases b with ⟨q,t⟩
  cases s <;> cases q <;> simp [offsetAt] at h₀ ht hv hh ⊢ <;> omega

theorem unused {x : Fin N} {u : ℕ} (hm : 128*n+100 ≤ N) (P : Prefix H Q n)
    (hc : ∀ v ∈ P.X.pos, v ∈ H.piece.pos ∨ ∃ i : Entry n,
        v = value z p (hub i) ∨ v = value z p (endpt i))
    (ht : 4*offsetAt s x < N) (h₀ : offsetAt s x = pad p s + u)
    (hu : 7*n+21 ≤ u) (hf : u%21 ∈ free s) : x ∉ P.X.pos := by
  intro hx
  rcases hc x hx with hv|⟨i,hi|hi⟩
  · obtain ⟨v,hvv,he⟩ := mem_image.mp hv
    have hh : x.val ∈ used H.A H.f := mem_image.mpr ⟨v,hvv,congrArg Fin.val he⟩
    rw [H.positions,Prune.slots] at hh
    simp only [mem_insert,mem_singleton] at hh
    cases s <;> simp [offsetAt] at ht h₀ <;> split_ifs at hh <;> omega
  · have he := eq_slot hm (inside i).1 hi ht h₀
    have hh := (Pendant.Table.slots i.1.val i.2).2.1
    change (hub i).2 ≤ _ at hh
    rw [he] at hh
    dsimp only at hh
    omega
  exact free_not_tip hf (by omega) (eq_slot hm (inside i).2 hi ht h₀)

def FreeAt (p s : Bool) (k : ℕ) (x : Fin N) :=
  9*k ≤ 20*offsetAt s x ∧ 20*offsetAt s x ≤ 11*k ∧
  ∃ u : ℕ, offsetAt s x = pad p s + u ∧ u%21 ∈ free s

def Supported (P : Prefix H Q n) (p : Bool) :=
  ∀ k, 2000 ≤ k → 4+28*n ≤ k → 10*k ≤ N-1 →
    ∀ s x, FreeAt p s k x → x ∉ P.X.pos

theorem supported (P : Prefix H Q n) (hm : 128*n+100 ≤ N) : ∃ p, Supported P p := by
  obtain ⟨p,hp⟩ := P.positions
  refine ⟨p,?_⟩
  rintro k hk h₁ h₂ s x ⟨hx,hy,u,hu,hf⟩
  have := pad_le p s
  exact unused hm P hp (by omega) hu (by omega) hf

end RandomTree.Prune.Periodic
