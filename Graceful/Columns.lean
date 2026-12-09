import Graceful.FrameBound

noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Slot
open scoped Classical
variable {N : ℕ} {hn : 0 < N} {k : ℕ} {S : Row N → Finset (Slot N)}

theorem Light.par (h : Light hn S k) {a : Row N → Fin N}
    (hi : Injective a) : Light hn (fun t => insert (parent (a t)) (S t)) (k+1) :=
  h.adjoin (fun _ _ he => hi (congrArg Prod.snd he))

theorem Light.loc (h : Light hn S k) {a : Row N → Fin N}
    (hi : Injective a) : Light hn (fun t => insert (pos (a t)) (S t)) (k+1) :=
  h.adjoin (fun _ _ he => hi (congrArg Prod.snd he))

theorem Light.dist (h : Light hn S k) {f : Row N → ℕ}
    (hf : ∀ t, f t < N) (hi : Injective f) :
    Light hn (fun t => insert (diff (f t)) (S t)) (k+1) := by
  apply h.adjoin
  intro t u he
  simp only [comp_apply,draw,dif_pos (hf _),Prod.mk.injEq] at he
  exact hi (congrArg Fin.val he.2)

theorem Samples.trivial (hn : 0 < N) : Samples hn (fun _ => True) :=
  ⟨_,(light_empty hn).weaken (Nat.zero_le _),by simp [Coherent]⟩

def point (b : Bool) (a : Fin N) : Slot N := if b then pos a else parent a

def Central (a : Fin N) := 44*N ≤ 100*a.val ∧ 100*a.val ≤ 56*N

def Ordinary (N d : ℕ) := 8*N ≤ 100*d ∧ 100*d ≤ 40*N

def Pivot (N s : ℕ) := 46*N ≤ 100*s ∧ 100*s ≤ 50*N

def hub (b : Bool) (Z : Finset (Slot N)) :=
  ∃ a : Fin N, Central a ∧ Z = {point b a}

def auxiliary (N : ℕ) (Z : Finset (Slot N)) := ∃ d, Ordinary N d ∧ Z = {diff d}

def link (b : Bool) (a c : Fin N) (Z : Finset (Slot N)) :=
  Z.card = 4 ∧ Switch (bag Z) (point b a) (point b c)

def bridge (N d e : ℕ) (Z : Finset (Slot N)) :=
  ∃ s, Pivot N s ∧ Z = {diff s,diff (s-d),diff (s-e)}

def shift (N d s : ℕ) (Z : Finset (Slot N)) :=
  Z.card = 3 ∧ Switch (bag Z + unitSlot (diff (s-d))) (diff d) (diff s)

def role : Fin 5 → Fin 3
  | 0 => 0
  | 1 | 2 => 1
  | _ => 2

def indexed (Z : Finset (Slot N)) := ∃ v : Fin 5 → Slot N,
  (∀ i, v i ∈ Z ∧ part (v i) = role i) ∧ bag Z = ∑ i, unitSlot (v i)

def privatePath (Z : Finset (Slot N)) := Z.card = 5 ∧ Tiled (bag Z) ∧ indexed Z ∧
  ∀ i ∈ Z, match i with
    | diff d => Ordinary N d
    | _ => True

theorem hub_samples (hN : 1000 ≤ N) (b : Bool) : Samples hn (hub (N:=N) b) := by
  let a := fun t : Row N => (⟨N/2+t.val,by omega⟩ : Fin N)
  have hi : Injective a := fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  refine ⟨fun t => {point b (a t)},?_,fun t =>
    ⟨⟨a t,by dsimp [Central,a];constructor <;> omega,rfl⟩,?_,?_⟩⟩
  · cases b
    · exact ((light_empty hn).par hi).weaken (l:=5) (by decide)
    · exact ((light_empty hn).loc hi).weaken (l:=5) (by decide)
  · cases b <;> simp [point,Safe,a] <;> omega
  simp [Coherent]

theorem aux_samples (hN : 1000 ≤ N) : Samples hn (auxiliary N) := by
  let d := fun t : Row N => N/5+t.val
  have hi : Injective d := fun _ _ he => Fin.ext (Nat.add_left_cancel he)
  refine ⟨_,((light_empty hn).dist (f:=d) (by intro t;dsimp [d];omega) hi).weaken (l:=5) (by decide),
    fun t => ⟨⟨d t,by dsimp [Ordinary,d];constructor <;> omega,rfl⟩,?_,?_⟩⟩
  · simp [d,Safe];omega
  simp [Coherent]

end RandomTree.Reserve
