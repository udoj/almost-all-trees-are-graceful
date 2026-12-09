import Graceful.Expansion
import Mathlib.Combinatorics.Hall.Basic

/-! A sparse supply of choices that works for every admissible deletion at once. -/
noncomputable section
namespace RandomTree.Reserve
open Finset
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def back (g : W → Finset V) (i : V) := univ.filter fun w => i ∈ g w
omit [DecidableEq W] in
theorem back_sum (g : W → Finset V) : ∑ i, (back g i).card = ∑ w, (g w).card := by
  unfold back
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [← card_filter,filter_mem_eq_inter,univ_inter]

def Works (t : V → Finset W) (R : Finset W) : Prop :=
  ∀ S : Finset W, R ⊆ S → S.card = Fintype.card V →
    ∃ f : V → W, Function.Injective f ∧ (∀ i, f i ∈ t i) ∧ univ.image f = S

theorem robust (R : Finset W) (hn : 2 ≤ Fintype.card V)
    (hr : 2*Fintype.card V ≤ 3*R.card) (hm : Fintype.card W ≤ 2*Fintype.card V) :
    ∃ t : V → Finset W, (∑ i, (t i).card) ≤ 96*Fintype.card V ∧ Works t R := by
  obtain ⟨f,hf,ef⟩ := expansion (V:=V) (W:=↥R)
    (by rw [Fintype.card_coe];omega) (by rw [Fintype.card_coe];omega)
  obtain ⟨g,hg,eg⟩ := expansion hm (by omega)
  let t := fun i => (f i).image Subtype.val ∪ back g i
  refine ⟨t,?_,?_⟩
  · have hbound (i : V) : (t i).card ≤ 32 + (back g i).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (hf i)) _)
    apply (sum_le_sum (s:=univ) (fun i _ => hbound i)).trans
    rw [sum_add_distrib,back_sum,sum_const,smul_eq_mul,card_univ]
    have he := sum_le_sum (s:=univ) (fun w _ => hg w)
    rw [sum_const,smul_eq_mul,card_univ] at he
    omega
  intro S hrs hS
  let T := fun i => t i ∩ S
  have hall (U : Finset V) : U.card ≤ (U.biUnion T).card := by
    by_cases hu : 2*U.card ≤ Fintype.card V
    · have hsub : (U.biUnion f).image Subtype.val ⊆ U.biUnion T := by
        intro w hw
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
        obtain ⟨i,hi,hiv⟩ := mem_biUnion.mp hv
        exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr
          ⟨mem_union_left _ (mem_image_of_mem _ hiv),hrs v.property⟩⟩
      have hle := card_le_card hsub
      rw [card_image_of_injective _ Subtype.val_injective] at hle
      exact (ef U (by rw [Fintype.card_coe];omega)).trans hle
    by_contra! hlt
    have hs : U.biUnion T ⊆ S := by
      intro w hw
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hw
      exact (mem_inter.mp hi).2
    let k := Fintype.card V - U.card + 1
    have hu' := card_le_univ U
    have hk : k ≤ (S \ U.biUnion T).card := by
      rw [card_sdiff hs,hS]
      unfold k
      omega
    obtain ⟨Z,_,hz,he⟩ := exists_subsuperset_card_eq (empty_subset _) (Nat.zero_le k) hk
    have avoid : Z.biUnion g ⊆ Uᶜ := by
      intro i hi
      obtain ⟨w,hw,hiw⟩ := mem_biUnion.mp hi
      obtain ⟨hwS,hwT⟩ := mem_sdiff.mp (hz hw)
      apply mem_compl.mpr
      intro hiU
      apply hwT
      exact mem_biUnion.mpr ⟨i,hiU,mem_inter.mpr
        ⟨mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hiw⟩),hwS⟩⟩
    have he' : 4*Z.card ≤ 3*Fintype.card V := by
      rw [he]
      unfold k
      omega
    have hh := (eg Z he').trans (card_le_card avoid)
    rw [card_compl,he] at hh
    unfold k at hh
    omega
  obtain ⟨u,hin,hu⟩ := (all_card_le_biUnion_card_iff_exists_injective T).mp hall
  refine ⟨u,hin,fun i => (mem_inter.mp (hu i)).1,?_⟩
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr (fun i _ => (mem_inter.mp (hu i)).2)
  rw [card_image_of_injective _ hin,card_univ,hS]

theorem reserve_graph {W : Type} [Fintype W] [DecidableEq W]
    (R Q : Finset W) (h : ℕ) (hp : R ∪ Q = univ)
    (hd : Disjoint R Q) (hr : 2*Q.card ≤ R.card) (hq : 1 ≤ Q.card) (hh : 2*h ≤ Q.card) :
    let n := R.card + Q.card - h
    ∃ t : Fin n → Finset W, (∑ i, (t i).card) ≤ 96*n ∧
      ∀ B ⊆ Q, B.card = h →
      ∃ f : Fin n → W, Function.Injective f ∧ (∀ i, f i ∈ t i) ∧ univ.image f = univ \ B := by
  let n := R.card + Q.card - h
  have hW : Fintype.card W = R.card + Q.card := by
    rw [← card_union_of_disjoint hd,hp,card_univ]
  obtain ⟨t,ht,hw⟩ := robust (V:=Fin n) R (by rw [Fintype.card_fin];unfold n;omega)
    (by rw [Fintype.card_fin];unfold n;omega) (by rw [Fintype.card_fin];unfold n;omega)
  rw [Fintype.card_fin] at ht
  refine ⟨t,ht,?_⟩
  intro B hb hb'
  apply hw
  · exact fun w hw => mem_sdiff.mpr ⟨mem_univ w,fun h => disjoint_left.mp hd hw (hb h)⟩
  rw [card_sdiff (subset_univ B),card_univ,hW,hb',Fintype.card_fin]

end RandomTree.Reserve
