import Graceful.Five
import Graceful.Pairs
import Graceful.Absorption

/-! Realize the incidence matrix on actual labels and differences. -/
noncomputable section
namespace RandomTree.Placement
open Finset Function Slot
open scoped Classical
variable {N : ℕ} {U : Finset (Slot N)}

def entry (z : Triple N) : Role → Slot N
  | 0 => parent z.1
  | 1 => pos z.2.1
  | 2 => pos z.2.2
  | 3 => diff (distLabel z.1 z.2.1)
  | 4 => diff (distLabel z.2.1 z.2.2)

def slots (z : Triple N) := univ.image (entry z)

def paths (U : Finset (Slot N)) := univ.filter fun z => slots z ⊆ U ∧ Injective (entry z)

theorem legal (z : ↥(paths U)) : slots z.val ⊆ U ∧ Injective (entry z.val) :=
  (mem_filter.mp z.property).2

theorem path_bag_eq (z : ↥(paths U)) :
    bag (slots z.val) = pathBag z.val.1 z.val.2.1 z.val.2.2 := by
  rw [bag,slots,sum_image (legal z).2.injOn]
  have h : (∑ r, unitSlot (entry z.val r)) = pathBag z.val.1 z.val.2.1 z.val.2.2 := by
    simp [Role,Fin.sum_univ_succ,entry,pathBag]
    ac_rfl
  exact h

theorem tiled_path (z : ↥(paths U)) : Tiled (bag (slots z.val)) := by
  rw [path_bag_eq]
  exact Tiled.path _ _ _

theorem path_size (z : ↥(paths U)) : (slots z.val).card = 5 := by
  rw [slots,card_image_of_injective _ (legal z).2,card_univ,Fintype.card_fin]

theorem path_profile (z : ↥(paths U)) (j : Fin 3) : profile (slots z.val) j = quota 1 j := by
  rw [profile,group,card_filter,slots,sum_image (legal z).2.injOn]
  simp only [Role,Fin.sum_univ_succ]
  fin_cases j <;> rfl

def within (U : Finset (Slot N)) (A : Finset (Slot N)) : Finset ↥U :=
  univ.filter fun i => i.val ∈ A

theorem within_card {A : Finset (Slot N)} (ha : A ⊆ U) : (within U A).card = A.card := by
  have hu : (within U A).image Subtype.val = A := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2
    intro hi
    exact mem_image.mpr ⟨⟨i,ha hi⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  rw [← card_image_of_injective _ Subtype.val_injective,hu]

def side (U : Finset (Slot N)) (i : ↥U) := part i.val
def block (U : Finset (Slot N)) (z : ↥(paths U)) := within U (slots z.val)

theorem side_size (U : Finset (Slot N)) (j : Fin 3) :
    (Fractional.fiber (side U) j).card = profile U j := by
  have he : Fractional.fiber (side U) j = within U (group U j) := by
    ext i
    simp [within,Fractional.fiber,side,group,i.property]
  rw [he,within_card (A:=group U j) (filter_subset _ _)]
  rfl

theorem block_profile (z : ↥(paths U)) (j : Fin 3) :
    ((block U z).filter fun i => side U i = j).card = if j = 0 then 1 else 2 := by
  have he : ((block U z).filter fun i => side U i = j) =
      within U (group (slots z.val) j) := by
    ext i
    simp [block,within,side,group]
  rw [he,within_card (A:=group (slots z.val) j) ((filter_subset _ _).trans (legal z).1)]
  simpa [quota] using path_profile z j

def draw (hn : 0 < N) : Slot N → Draw N
  | parent a => (false,a)
  | pos a => (false,a)
  | diff d => (true,if hd : d < N then ⟨d,hd⟩ else ⟨0,hn⟩)

theorem at_draw (hn : 0 < N) (z : Triple N) (r : Role) :
    draw hn (entry z r) = index z r := by
  have hl (a b : Fin N) : distLabel a b < N := (length a b).isLt
  fin_cases r <;> simp [entry,draw,index,length,hl]

theorem block_pair (U : Finset (Slot N)) (hn : 0 < N) (i j : ↥U) (hne : i ≠ j) :
    (univ.filter (fun z => i ∈ block U z ∧ j ∈ block U z)).card ≤ 80*N := by
  let A := fun r : Role => univ.filter (fun z : Triple N =>
    index z r = draw hn i.val ∧ draw hn j.val ∈ others z r)
  have ha (z : ↥(paths U)) (hz : z ∈ univ.filter (fun z => i ∈ block U z ∧ j ∈ block U z)) :
      z.val ∈ univ.biUnion A := by
    obtain ⟨hu,hv⟩ := (mem_filter.mp hz).2
    obtain ⟨r,_,hr⟩ := mem_image.mp (mem_filter.mp hu).2
    obtain ⟨s,_,hs⟩ := mem_image.mp (mem_filter.mp hv).2
    have h : s ≠ r := by
      rintro rfl
      exact hne (Subtype.ext (hr.symm.trans hs))
    refine mem_biUnion.mpr ⟨r,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
    · rw [← hr,at_draw]
    exact mem_image.mpr ⟨s,mem_erase.mpr ⟨h,mem_univ _⟩,by rw [← hs,at_draw]⟩
  refine (card_le_card_of_injOn Subtype.val ha Subtype.val_injective.injOn).trans
    (card_biUnion_le.trans ?_)
  have hh := sum_le_card_nsmul univ (fun r => (A r).card) (16*N)
    (fun r _ => shared_bound r (draw hn i.val) (draw hn j.val))
  simpa [Role,smul_eq_mul,← mul_assoc] using hh

end RandomTree.Placement
