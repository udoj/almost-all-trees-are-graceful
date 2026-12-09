import Graceful.LinkCounts

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

def central (m : ℕ) : Slot (m+1) → Prop
  | parent a | pos a => Reserve.Central a
  | diff d => small m d

def centres (U : Slots m) (j : Fin 3) :=
  univ.filter fun u : ↥U => part u.val = j ∧ central m u.val

def number : Slot (m+1) → ℕ
  | parent a | pos a => a.val
  | diff d => d

def centred (m : ℕ) (j : Fin 3) (i : ℕ) : Slot (m+1) :=
  if j = 0 then parent (lab m i) else if j = 1 then pos (lab m i) else diff i

def interval (m : ℕ) := Ico (46*m/100) (50*m/100)

theorem central_facts (hm : 100000 ≤ m) (j : Fin 3) {i : ℕ} (hi : i ∈ interval m) :
    part (centred m j i) = j ∧ central m (centred m j i) ∧ number (centred m j i) = i := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hi
  have hv := lab_val (show i ≤ m by omega)
  fin_cases j <;> simp [centred,central,part,number,Reserve.Central,small,hv] <;> omega

def Plenty (U : Slots m) (k : ℕ) := ∀ j, k+8 ≤ (centres U j).card

variable (a : Size m K q ξ p)
include a

theorem Size.centre (j : Fin 3) :
    Risk (m:=m) p K q ξ 1 (fun U => count m q + 8 ≤ (centres U j).card) := by
  have hm := a.N
  let F := fun i => ({centred m j i} : Slots m)
  have hi (i) (h : i ∈ interval m) : i ≤ m := by
    have := (mem_Ico.mp h).2
    omega
  have hh : Requests K m 1 (interval m) F := by
    refine ⟨by have := a.upper;omega,by decide,?_,?_,?_⟩
    · have h0 := thin_empty (m:=m) (interval m)
      fin_cases j
      · exact h0.num false (f:=id) hi injective_id.injOn
      · exact h0.num true (f:=id) hi injective_id.injOn
      exact h0.diff (f:=id) hi injective_id.injOn
    · intro i ht u hu
      rw [mem_singleton.mp hu]
      obtain ⟨h1,h2⟩ := mem_Ico.mp ht
      fin_cases j
      · exact valid_site false (lab m i) (.inl (by omega))
      · exact valid_site true (lab m i) (.inl (by omega))
      exact valid_diff (d:=i) (by omega) (by omega) a.upper
    intro i _
    simp [Reserve.Coherent,F]
  refine (a.enough hh (by rw [interval,Nat.card_Ico];omega)).weaken ?_
  intro V hv
  refine hv.trans (choose_many _ (fun u => number u.val) ?_)
  intro t ht
  obtain ⟨h1,h2⟩ := mem_filter.mp ht
  obtain ⟨hp,hc,hn⟩ := central_facts hm j h1
  exact ⟨⟨centred m j t,h2 (mem_singleton_self _)⟩,mem_filter.mpr ⟨mem_univ _,hp,hc⟩,hn⟩

theorem Size.centres :
    Risk (m:=m) p K q ξ (3*1) (fun U => Plenty U (count m q)) := by
  simpa only [Plenty,Fintype.card_fin] using
    (Risk.all (I:=Fin 3) (F:=fun j (U : Slots m) => count m q + 8 ≤ (Supply.centres U j).card)
      (fun j => a.centre j))

end RandomTree.Supply
