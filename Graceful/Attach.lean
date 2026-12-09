import Graceful.Exchange

/-! Five switches attach a private path to any vector with the
correct numbers of parents, positions and differences. -/
noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Slot
open scoped Classical
variable {N m : ℕ} {U : Slot N → Prop}

def Fits (D : Bag N) := ∃ t : Fin 5 → Slot N,
  (∀ i, eligible (t i) ∧ part (t i) = role i) ∧ D = ∑ i, unitSlot (t i)

theorem Stock.attach (h : Stock U m) {D : Bag N} (hd : Fits D) :
    Make U m 50 (fun A => Flexible A D) := by
  obtain ⟨t,ht,rfl⟩ := hd
  apply h.path.start (k:=5) (l:=45) (univ.image t) (card_image_le.trans (by simp))
  rintro X ⟨hx,hx',⟨s,hs,he⟩,hel⟩ hdis
  refine ⟨hx,?_⟩
  have hg (i : Fin 5) (_ : i ∈ (univ : Finset (Fin 5))) :
      Make U m 9 (fun A => Switch A (s i) (t i)) := by
    have hs' : eligible (s i) := by
      have hh := hel (s i) (hs i).1
      revert hh
      cases s i <;> exact fun ha => ha
    apply h.exchange hs' (ht i).1 ((hs i).2.trans (ht i).2.symm)
    intro hh
    exact disjoint_left.mp hdis (hs i).1 (hh.symm ▸ mem_image_of_mem t (mem_univ i))
  have hh := make_sum univ (fun _ => 9) (fun i A => Switch A (s i) (t i)) hg
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mem_univ,true_implies] at hh
  apply hh.map
  rintro A ⟨J,hJ,rfl⟩
  rw [add_comm,he]
  exact flexible_of_switches s t J (he ▸ hx') hJ

def supports (j : Fin 3) (A : Bag N) :=
  ∀ i, eligible i → part i = j → Fits (A + unitSlot i)

def hole : Fin 3 → Fin 5
  | 0 => 0
  | 1 => 1
  | _ => 3

theorem hole_role (j : Fin 3) : role (hole j) = j := by fin_cases j <;> rfl

def single (j : Fin 3) (A : Bag N) := ∃ i, eligible i ∧ part i = j ∧ A = unitSlot i

theorem Stock.one (h : Stock U m) (j : Fin 3) : Make U m 1 (single j) := by
  fin_cases j
  · apply (h.hubs false).make
    rintro _ ⟨a,_,rfl⟩
    exact ⟨card_singleton _,parent a,trivial,rfl,by simp [bag,point]⟩
  · apply (h.hubs true).make
    rintro _ ⟨a,_,rfl⟩
    exact ⟨card_singleton _,pos a,trivial,rfl,by simp [bag,point]⟩
  apply h.aux.make
  rintro _ ⟨d,hd,rfl⟩
  exact ⟨card_singleton _,diff d,hd,rfl,by simp [bag]⟩

theorem Stock.four (h : Stock U m) (j : Fin 3) : Make U m 4 (supports j) := by
  let s := univ.erase (hole j)
  have hs : s.card = 4 := by simp [s,card_erase_of_mem]
  have hh := make_sum s (fun _ => 1) (fun i => single (role i)) (fun i _ => h.one (role i))
  simp only [sum_const,smul_eq_mul,mul_one,hs] at hh
  apply hh.map
  rintro A ⟨f,hf,rfl⟩ x hx he
  have ht (i : Fin 5) : ∃ u, eligible u ∧ part u = role i ∧
      (if i = hole j then unitSlot x else f i) = unitSlot u := by
    split
    next hi => exact ⟨x,hx,by rw [hi,hole_role,he],rfl⟩
    next hi => exact hf i (mem_erase.mpr ⟨hi,mem_univ _⟩)
  choose v hv using ht
  refine ⟨v,fun i => ⟨(hv i).1,(hv i).2.1⟩,?_⟩
  rw [← sum_erase_add _ _ (mem_univ (hole j))]
  congr 1
  · exact sum_congr rfl fun i hi => by simpa [(mem_erase.mp hi).1] using (hv i).2.2
  simpa using (hv (hole j)).2.2

end RandomTree.Reserve
