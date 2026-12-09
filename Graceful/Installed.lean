import Graceful.Populate

/-! A reserve chosen after the colouring. Only the flexible set must
reach the two ends of the label interval. All new positions avoid
the outer tenths and all new lengths are at most nine tenths. -/
noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Slot Colour Real Filter
open scoped Classical Topology
variable {N m l : ℕ} {U : Slot N → Prop} {R Q D S : Finset (Slot N)}

structure Sizes (R Q : Finset (Slot N)) (l : ℕ) : Prop where
  disjoint : Disjoint R Q
  inside : ∀ i ∈ R ∪ Q, eligible i
  ratio : ∀ j, 2*profile Q j ≤ profile R j
  pos : ∀ j, 1 ≤ profile Q j
  quota_le : ∀ j, 2*quota l j ≤ profile Q j

theorem Stock.ready (h : Stock U m) (hs : Sizes R Q l) :
    ∃ k ≤ 4804*(R.card+Q.card), Make U m k (fun A => Ready (A+bag R) Q l) := by
  have hp (j : Fin 3) :
      ∃ k ≤ 4804*((group R j).card + (group Q j).card),
        Make U m k (fun A => CanOmit (A + bag (group R j)) (group Q j) (quota l j)) := by
    have hd : Disjoint (group R j) (group Q j) :=
      hs.disjoint.mono (filter_subset _ _) (filter_subset _ _)
    apply h.one_part (j:=j) hd (hs.ratio j) (hs.pos j) (hs.quota_le j)
    intro i hi
    rcases mem_union.mp hi with hr|hq
    · exact ⟨hs.inside i (mem_union_left _ (mem_filter.mp hr).1),(mem_filter.mp hr).2⟩
    exact ⟨hs.inside i (mem_union_right _ (mem_filter.mp hq).1),(mem_filter.mp hq).2⟩
  choose k hk hm using hp
  have hh := make_sum univ k (fun j A => CanOmit (A + bag (group R j)) (group Q j) (quota l j))
    (fun j _ => hm j)
  refine ⟨_,?_,hh.map ?_⟩
  · have hr := group_profile R
    have hq := group_profile Q
    rw [Fin.sum_univ_three]
    unfold profile at hr hq
    have := hk 0
    have := hk 1
    have := hk 2
    omega
  rintro _ ⟨f,hf,rfl⟩
  have ht := ready_of_parts (U:=fun j => f j + bag (group R j)) (fun j => hf j (mem_univ _))
  simpa only [sum_add_distrib,bag_groups] using ht

structure Installed (U : Slot N → Prop) (R Q D X : Finset (Slot N)) (l : ℕ) : Prop where
  count : X.card ≤ 4804*(R.card+Q.card)
  fresh : Fresh U (D ∪ (R ∪ Q)) X
  ready : Ready (bag X+bag R) Q l

theorem Stock.install (h : Stock U m) (hs : Sizes R Q l)
    (hb : D.card + 4805*(R.card+Q.card) ≤ m) :
    ∃ X, Installed U R Q D X l := by
  obtain ⟨k,hk,hu⟩ := h.ready hs
  have ht := card_union_le D (R ∪ Q)
  have hu' := card_union_le R Q
  obtain ⟨X,hx,hx',hh⟩ := hu (D ∪ (R ∪ Q)) (by omega)
  exact ⟨X,hx.le.trans hk,hx',hh⟩

end RandomTree.Reserve
