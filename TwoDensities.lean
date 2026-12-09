import TreeClasses
import Peeling

/-! A deterministic consequence of the same matching theorem. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Shapes Filter
open scoped Classical Topology
variable {n k d s a t : ℕ} {G : SimpleGraph (Fin n)} {z : Fin n}

def branchCentres (G : SimpleGraph (Fin n)) := selected fun v => 8 ≤ G.degree v
def attachments (G : SimpleGraph (Fin n)) := selected (ParentSite G)

theorem selected_count {p : Fin n → Prop} (A : Finset (Fin n)) :
    (selected p).card ≤ (selected p ∩ A).card + (n-A.card) := by
  have h := card_union_add_card_inter (selected p) A
  have hh : (selected p ∪ A).card ≤ n := by simpa using card_le_univ (selected p ∪ A)
  omega

theorem population (ht : G.IsTree) (z : Fin n) (hd : 0 < d) (hs' : 1 ≤ s) (hs : s ≤ d)
    (hn : 4*d*volume k ≤ n)
    (hb : (affected G k).card*(4*d) ≤ n)
    (hp : t ≤ (selected (support G z)).card) (hq : t ≤ (selected (tall G z)).card)
    (hpop : (4*volume k)*(n/s) ≤ t) :
    ∃ (W : Finset (Fin n)) (D : Sites G z k (n/s) (n/d)),
      Region G z W (4*d) k ∧ n-W.card ≤ n/d ∧ D.parents ⊆ W := by
  let U := univ \ affected G k
  have hu : n-U.card = (affected G k).card := by
    have hh := card_sdiff_add_card_eq_card (subset_univ (affected G k))
    rw [card_univ,Fintype.card_fin] at hh
    unfold U;omega
  have hcl := clear_set G k
  obtain ⟨W,hW,hr,hb',ha⟩ := hcl.region ht z hd (by rw [hu];exact hb) (by rwa [mul_comm])
  have hw : Clean G k W := fun i hi => hcl i (hW hi)
  have hvol : 1 ≤ volume k := by unfold volume; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hdb : n/d ≤ n/s := Nat.div_le_div_left hs hs'
  have hdp : 1 ≤ n/s := (Nat.le_div_iff_mul_le hs').mpr (by rw [one_mul];nlinarith only [hs,hvol,hn])
  have hume : n/s ≤ volume k*(n/s) := Nat.le_mul_of_pos_left _ hvol
  have hsize : volume k*(n/s+n/d)+ (n-W.card) + 1 ≤ t := by
    have hh := Nat.mul_le_mul_left (volume k) hdb
    rw [mul_add]
    rw [mul_assoc] at hpop
    omega
  let A := selected (support G z) ∩ W
  let B := branchCentres G ∩ W
  have hp' : volume k*(0+n/s) ≤ A.card := by
    have := selected_count (p:=support G z) W
    unfold A;rw [zero_add];rw [mul_add] at hsize;omega
  have hq' : volume k*(n/s+n/d) ≤ B.card := by
    have hi : selected (tall G z) ∩ W ⊆ insert z B := by
      intro v hv
      obtain ⟨h,hw'⟩ := mem_inter.mp hv
      rcases mem_selected.mp h with h|h
      · exact mem_insert_of_mem (mem_inter.mpr ⟨mem_selected.mpr h,hw'⟩)
      exact mem_insert.mpr (.inl h.1)
    have hh := (card_le_card hi).trans (card_insert_le z B)
    have := selected_count (p:=tall G z) W
    omega
  have hempty : Separated G z k ∅ := by constructor <;> simp
  obtain ⟨P,hP,cp,_,he⟩ := add_sites hw ha hempty (show A ⊆ W from inter_subset_right)
    (n/s) (by simpa using hp')
  rw [empty_union] at he
  obtain ⟨Q,hQ,cq,hpq,hsep⟩ := add_sites hw ha he (show B ⊆ W from inter_subset_right)
    (n/d) (by rwa [cp])
  refine ⟨W,⟨P,Q,cp,cq,hpq,?_,?_,hsep⟩,hr,hb',hP.trans inter_subset_right⟩
  · intro i hi
    obtain ⟨x,y,hx,hy,hn',dx,dy,_⟩ := mem_selected.mp (mem_inter.mp (hP hi)).1
    exact ⟨x,y,hx,hy,hn',dx,dy⟩
  exact fun i hi => mem_selected.mp (mem_inter.mp (hQ hi)).1

end RandomTree.Prune
