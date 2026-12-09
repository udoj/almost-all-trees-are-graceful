import Graceful.ExactPaths

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

def groupShare (q : ℝ) := density5 q/2
def largeGroups (q : ℝ) (U : Slots m) :=
  ∀ j, groupShare q*((m+1:ℕ):ℝ) ≤ (profile (Reserve.ordinarySlots U) j:ℝ)

theorem groupShare_pos (hq : 0 < q) : 0 < groupShare q :=
  div_pos (Placement.density_pos hq) (by norm_num)

variable (a : Size m K q ξ p)
include a

theorem Size.group (j : Fin 3) : Risk (m:=m) p K q ξ 1
    (fun U => groupShare q*((m+1:ℕ):ℝ) ≤ (profile (Reserve.ordinarySlots U) j:ℝ)) := by
  have hm := a.N
  let S := Ico (m/5) (m/4)
  let F := fun i => ({centred m j i} : Slots m)
  have hi (i) (h : i ∈ S) : i ≤ m := by
    have := (mem_Ico.mp h).2;omega
  have hh : Requests K m 1 S F := by
    refine ⟨by have := a.upper;omega,by decide,?_,?_,?_⟩
    · have h0 := thin_empty (m:=m) S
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
  refine (a.enough hh (by unfold S;rw [Nat.card_Ico];omega)).weaken ?_
  intro V hv
  have hb : (kept S F V).card ≤ profile (Reserve.ordinarySlots V) j := by
    refine le_trans (card_le_card (t:=(RandomTree.group (Reserve.ordinarySlots V) j).image number) ?_) card_image_le
    intro i ht
    apply mem_image.mpr
    obtain ⟨h1,h2⟩ := mem_filter.mp ht
    have hi' := lab_val (hi i h1)
    obtain ⟨ho,hp⟩ := mem_Ico.mp h1
    have he : Reserve.eligible (centred m j i) ∧ part (centred m j i) = j ∧
        number (centred m j i) = i := by
      fin_cases j <;> simp [centred,Reserve.eligible,part,number,Reserve.Ordinary,hi']
      omega
    exact ⟨centred m j i,mem_filter.mpr ⟨mem_filter.mpr ⟨h2 (mem_singleton_self _),he.1⟩,
      he.2.1⟩,he.2.2⟩
  have h1 : count m q ≤ profile (Reserve.ordinarySlots V) j :=
    le_trans (by omega : count m q ≤ (kept S F V).card) hb
  have h2 : density5 q*m ≤ (profile (Reserve.ordinarySlots V) j:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  unfold groupShare
  have h : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  push_cast
  linarith only [h2,mul_le_mul_of_nonneg_left h (Placement.density_pos a.positive).le]

theorem Size.groups : Risk (m:=m) p K q ξ (3*1) (largeGroups q) := by
  simpa only [largeGroups,Fintype.card_fin] using
    (Risk.all (I:=Fin 3) (F:=fun j (U : Slots m) => groupShare q*((m+1:ℕ):ℝ) ≤
      (profile (Reserve.ordinarySlots U) j:ℝ)) a.group)

end RandomTree.Supply
