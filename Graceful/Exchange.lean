import Graceful.Allocate

noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Slot
open scoped Classical
variable {N m : ℕ} {U : Slot N → Prop}

theorem Stock.between (h : Stock U m) (b : Bool) (a c : Fin N) (he : a ≠ c)
    (hc : Central a ∨ Central c) :
    Make U m 4 (fun A => Switch A (point b a) (point b c)) := by
  have hne : a.val ≠ c.val := fun hh => he (Fin.ext hh)
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact (h.near b a c hlt hc).make fun _ hu => hu
  exact (h.near b c a hgt hc.symm).make fun _ hu => ⟨hu.1,hu.2.2,hu.2.1⟩

theorem Stock.positions (h : Stock U m) (b : Bool) (a c : Fin N) :
    Make U m 9 (fun A => Switch A (point b a) (point b c)) := by
  apply (h.hubs b).start (k:=1) (l:=4+4) {point b a,point b c}
    ((card_insert_le _ _).trans (by simp))
  rintro _ ⟨x,hx,rfl⟩ hd
  have ha : a ≠ x := by
    rintro rfl
    exact disjoint_left.mp hd (mem_singleton_self _) (mem_insert_self _ _)
  have hc : c ≠ x := by
    rintro rfl
    exact disjoint_left.mp hd (mem_singleton_self _) (mem_insert_of_mem (mem_singleton_self _))
  refine ⟨card_singleton _,?_⟩
  apply (h.between b a x ha (.inr hx)).seq
  intro A hA
  apply (h.between b x c hc.symm (.inl hx)).map
  intro D hD
  simp only [bag,sum_singleton]
  rw [add_comm]
  exact hA.chain hD

theorem Stock.lengths (h : Stock U m) {d e : ℕ} (hd : Ordinary N d) (he : Ordinary N e)
    (hne : d ≠ e) :
    Make U m 9 (fun A => Switch A (diff d) (diff e)) := by
  apply (h.middle d e hd he).start (k:=3) (l:=3+3) ∅ (by simp)
  rintro _ ⟨s,hs,rfl⟩ _
  have h₀ : 0 < N := by
    have := hd.2
    have := he.2
    omega
  have h₁ : s ≠ s-d := by unfold Ordinary at hd;unfold Pivot at hs;omega
  have h₂ : s ≠ s-e := by unfold Ordinary at he;unfold Pivot at hs;omega
  have h₃ : s-d ≠ s-e := by unfold Ordinary at hd he;unfold Pivot at hs;omega
  have h₄ : Make U m 3 (fun A => Switch (A+unitSlot (diff (s-d))) (diff d) (diff s)) :=
    (h.across d s hd hs).make fun _ hu => hu
  have h₅ : Make U m 3 (fun A => Switch (A+unitSlot (diff (s-e))) (diff e) (diff s)) :=
    (h.across e s he hs).make fun _ hu => hu
  refine ⟨by simp [h₁,h₂,h₃],?_⟩
  apply h₄.seq
  intro A hA
  apply h₅.map
  intro D hD
  have hD' : Switch (D+unitSlot (diff (s-e))) (diff s) (diff e) := ⟨hD.2,hD.1⟩
  simp [bag,h₁,h₂,h₃]
  convert hA.chain hD' using 1
  ac_rfl

def eligible : Slot N → Prop
  | diff d => Ordinary N d
  | _ => True

theorem Stock.exchange (h : Stock U m) {u v : Slot N} (hu : eligible u) (hv : eligible v)
    (hp : part u = part v) (hne : u ≠ v) : Make U m 9 (fun A => Switch A u v) := by
  cases u <;> cases v <;> simp [part] at hp
  · exact h.positions false _ _
  · exact h.positions true _ _
  exact h.lengths hu hv (fun e => hne (congrArg _ e))

end RandomTree.Reserve
