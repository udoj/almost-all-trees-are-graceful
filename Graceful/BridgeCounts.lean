import Graceful.DifferenceLinks

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

def bridge (m d e s : ℕ) : Slots m := {diff s,diff (gap d s),diff (gap e s)}
def bridges (U : Slots m) (k : ℕ) :=
  ∀ d e, small m d → small m e → ∃ S : Finset ℕ, k ≤ S.card ∧
    ∀ s ∈ S, small m s ∧ compatible d s ∧ compatible e s ∧ bridge m d e s ⊆ U

theorem gap_inj {d u v : ℕ} (h : d ∉ Ico u v) :
    Set.InjOn (gap d) (↑(Ico u v)) := by
  intro i hi j hj he
  simp only [mem_coe,mem_Ico,gap] at h hi hj he
  omega

theorem gap_small {d s : ℕ} (hd : small m d) (hs : small m s) (h : d ≠ s) :
    small m (gap d s) := by unfold small gap at *;omega

theorem interval_away (hm : 100000 ≤ m) (d e : ℕ) :
    ∃ u v, m ≤ 200*(Ico u v).card ∧ d ∉ Ico u v ∧ e ∉ Ico u v ∧
      ∀ s ∈ Ico u v, small m s := by
  let x := m/3
  let b := m/50
  have ht (j : ℕ) (hj : j ≤ 2) (hd : d ∉ Ico (x+j*b) (x+j*b+b))
      (he : e ∉ Ico (x+j*b) (x+j*b+b)) :
      ∃ u v, m ≤ 200*(Ico u v).card ∧ d ∉ Ico u v ∧ e ∉ Ico u v ∧
        ∀ s ∈ Ico u v, small m s := by
    refine ⟨_,_,?_,hd,he,?_⟩
    · rw [Nat.card_Ico,Nat.add_sub_cancel_left];unfold b;omega
    intro s hs
    have hx := Nat.mul_le_mul_right b hj
    obtain ⟨h1,h2⟩ := mem_Ico.mp hs
    unfold small
    unfold x b at *
    omega
  by_cases h : (d ∉ Ico (x+0*b) (x+0*b+b) ∧ e ∉ Ico (x+0*b) (x+0*b+b))
  · exact ht 0 (by decide) h.1 h.2
  by_cases h' : (d ∉ Ico (x+1*b) (x+1*b+b) ∧ e ∉ Ico (x+1*b) (x+1*b+b))
  · exact ht 1 (by decide) h'.1 h'.2
  apply ht 2 le_rfl <;> simp only [mem_Ico] at h h' ⊢ <;> omega

theorem drop_bad {S : Finset ℕ} {d e k : ℕ} (hk : k+8 ≤ S.card)
    (h : ∀ s ∈ S, small m s ∧ d ≠ s ∧ e ≠ s ∧ bridge m d e s ⊆ U) :
    ∃ T : Finset ℕ, k ≤ T.card ∧
      ∀ s ∈ T, small m s ∧ compatible d s ∧ compatible e s ∧ bridge m d e s ⊆ U := by
  let B : Finset ℕ := {2*d,2*e,d/2,e/2}
  have hb : B.card ≤ 4 := by
    unfold B
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  refine ⟨S \ B,by have := le_card_sdiff B S;omega,?_⟩
  intro s hs
  obtain ⟨hi,hb'⟩ := mem_sdiff.mp hs
  obtain ⟨hx,hd,he,hu⟩ := h s hi
  simp only [B,mem_insert,mem_singleton] at hb'
  exact ⟨hx,by unfold compatible;omega,by unfold compatible;omega,hu⟩

variable (a : Size m K q ξ p)
include a

theorem Size.bridge_test {d e : ℕ} (hd : Supply.small m d) (he : Supply.small m e) :
    Risk (m:=m) p K q ξ 1 (fun U => ∃ S : Finset ℕ, count m q ≤ S.card ∧
      ∀ s ∈ S, Supply.small m s ∧ compatible d s ∧ compatible e s ∧ bridge m d e s ⊆ U) := by
  obtain ⟨u,v,hc,h1,h2,h3⟩ := interval_away a.N d e
  let S := Ico u v
  have hd' (s) (hs : s ∈ S) := gap_small hd (h3 s hs) (fun h => h1 (h.symm ▸ hs))
  have he' (s) (hs : s ∈ S) := gap_small he (h3 s hs) (fun h => h2 (h.symm ▸ hs))
  have hh (t : ℕ) (ht : Supply.small m t) : t ≤ m := by unfold Supply.small at ht;omega
  have ht : Requests K m 3 S (bridge m d e) := by
    refine ⟨by have := a.upper;omega,by decide,?_,?_,?_⟩
    · have ha := (thin_empty (m:=m) S).diff (fun i hi => hh _ (he' i hi)) (gap_inj h2)
      have hb := ha.diff (fun i hi => hh _ (hd' i hi)) (gap_inj h1)
      exact hb.diff (f:=id) (fun i hi => hh _ (h3 i hi)) injective_id.injOn
    · intro s hs j hj
      simp only [bridge,mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl
      · exact valid_diff (h3 s hs).1 (h3 s hs).2 a.upper
      · exact valid_diff (hd' s hs).1 (hd' s hs).2 a.upper
      exact valid_diff (he' s hs).1 (he' s hs).2 a.upper
    intro s _
    simp [Reserve.Coherent,bridge,tint]
  refine (a.enough ht hc).weaken ?_
  intro V hv
  apply drop_bad hv
  intro s hs
  obtain ⟨h,hf⟩ := mem_filter.mp hs
  exact ⟨h3 s h,fun h' => h1 (h'.symm ▸ h),fun h' => h2 (h'.symm ▸ h),hf⟩

theorem Size.bridges :
    Risk (m:=m) p K q ξ ((m+1)*(m+1)*1) (fun U => Supply.bridges U (count m q)) := by
  let F := fun (z : Label m × Label m) (U : Slots m) =>
    Supply.small m z.1.val → Supply.small m z.2.val →
      ∃ S : Finset ℕ, count m q ≤ S.card ∧ ∀ s ∈ S,
        Supply.small m s ∧ compatible z.1.val s ∧ compatible z.2.val s ∧ bridge m z.1.val z.2.val s ⊆ U
  have hh (z : Label m × Label m) : Risk p K q ξ 1 (F z) := by
    by_cases h : Supply.small m z.1.val ∧ Supply.small m z.2.val
    · exact (a.bridge_test h.1 h.2).weaken fun _ hw _ _ => hw
    exact Risk.trivial fun _ h1 h2 => (h ⟨h1,h2⟩).elim
  have hr := Risk.all (F:=F) hh
  simp only [Label,Fintype.card_prod,Fintype.card_fin] at hr
  refine hr.weaken ?_
  intro V h d s hd hs
  exact h (⟨d,by unfold Supply.small at hd;omega⟩,⟨s,by unfold Supply.small at hs;omega⟩) hd hs

end RandomTree.Supply
