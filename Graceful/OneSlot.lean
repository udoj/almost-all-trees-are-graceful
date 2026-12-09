import Graceful.Pools

noncomputable section
namespace RandomTree.Placement
open Finset Function Slot Fractional
open scoped Classical
variable {N : ℕ} {U : Finset (Slot N)}

private def rest (r : Role) (z : Triple N) : Fin N × Fin N × Bool :=
  match r with
  | 0 => (z.2.1,z.2.2,false)
  | 1 => (z.1,z.2.2,false)
  | 2 => (z.1,z.2.1,false)
  | 3 => (z.2.1,z.2.2,decide (z.1 ≤ z.2.1))
  | 4 => (z.1,z.2.1,decide (z.2.1 ≤ z.2.2))

private theorem recover (r : Role) (z w : Triple N) (h : entry z r = entry w r)
    (he : rest r z = rest r w) : z = w := by
  obtain ⟨a,x,y⟩ := z
  obtain ⟨b,u,v⟩ := w
  fin_cases r <;> simp [rest,entry,distLabel] at h he ⊢ <;> omega

private def possible : Slot N → Finset Role
  | parent _ => {0}
  | pos _ => {1,2}
  | diff _ => {3,4}

private theorem possible_role (r : Role) (z : Triple N) : r ∈ possible (entry z r) := by
  fin_cases r <;> simp [entry,possible]

theorem marginal_bound (F : Finset (PathIn U)) (i : ↥U) :
    (marginal F i).card ≤ 4*N^2 := by
  let A := fun r : Role => univ.filter (fun z : Triple N => entry z r = i.val)
  have ha (z : PathIn U) (hz : z ∈ marginal F i) :
      z.val ∈ (possible i.val).biUnion A := by
    obtain ⟨r,_,hr⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp hz).2).2
    exact mem_biUnion.mpr ⟨r,by rw [← hr];exact possible_role r _,mem_filter.mpr ⟨mem_univ _,hr⟩⟩
  have hh (r : Role) : (A r).card ≤ 2*N^2 := by
    have hin : Set.InjOn (rest (N:=N) r) ↑(A r) := by
      intro z hz w hw h
      obtain ⟨_,hz⟩ := mem_filter.mp hz
      obtain ⟨_,hw⟩ := mem_filter.mp hw
      exact recover r z w (hz.trans hw.symm) h
    refine (card_le_card_of_injOn (rest r) (fun _ _ => mem_univ _) hin).trans ?_
    simp only [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    exact le_of_eq (by ring)
  refine (card_le_card_of_injOn Subtype.val ha Subtype.val_injective.injOn).trans
    (card_biUnion_le.trans ?_)
  have hc : (possible i.val).card ≤ 2 := by cases i.val <;> simp [possible]
  refine (sum_le_card_nsmul _ _ _ (fun r _ => hh r)).trans ?_
  rw [smul_eq_mul]
  exact (Nat.mul_le_mul_right _ hc).trans (by omega)

end RandomTree.Placement
