import Graceful.RegionFringe

noncomputable section
namespace RandomTree.Shapes.Species
open Finset Filter SimpleGraph Prune
open scoped Classical Topology
variable {T : Type} {S : Species T} {N : ℕ} {G : SimpleGraph (Fin N)} {z a b v : Fin N}
    {R : Rooted G z} {f : Fin N → T} {L : ℕ}

theorem child_edge (h : b ∈ children R a) : G.Adj a b := by
  obtain ⟨hn,rfl⟩ := child_iff.mp h
  exact (R.step _ hn).symm

theorem child_below (h : b ∈ children R a) : R.Below a b :=
  .down .here (child_iff.mp h).1 (child_iff.mp h).2

theorem Coding.kid_vertex (hc : S.Coding R f) {x : T} (h : x ∈ S.kids (f a)) :
    ∃ b ∈ children R a, f b = x := by
  rw [hc] at h
  obtain ⟨b,hb,hx⟩ := Multiset.mem_map.mp h
  exact ⟨b,hb,hx⟩

theorem Coding.kids_le_degree (hc : S.Coding R f) (a : Fin N) :
    (S.kids (f a)).card ≤ G.degree a := by
  rw [hc.few_children,← SimpleGraph.card_neighborFinset_eq_degree]
  apply card_le_card
  intro b hb
  exact (G.mem_neighborFinset _ _).mpr (child_edge hb)

theorem neighbours_sub (R : Rooted G z) (a : Fin N) :
    G.neighborFinset a ⊆ insert (R.p a) (children R a) := by
  intro b hb
  have h := (G.mem_neighborFinset _ _).mp hb
  rcases R.all h with hh|hh
  · exact mem_insert.mpr (Or.inl hh.symm)
  have hn : b ≠ z := by
    intro he
    subst b
    exact h.ne (hh.symm.trans R.top)
  exact mem_insert_of_mem (child_iff.mpr ⟨hn,hh⟩)

theorem Coding.degree_eq (hc : S.Coding R f) (hn : a ≠ z) :
    G.degree a = (S.kids (f a)).card + 1 := by
  have hne : R.p a ∉ children R a := fun hh =>
    not_le_of_gt (child_depth hh) (R.decrease a hn).le
  have he : G.neighborFinset a = insert (R.p a) (children R a) := by
    apply Finset.Subset.antisymm (neighbours_sub R a)
    intro i hi
    apply (G.mem_neighborFinset _ _).mpr
    rcases mem_insert.mp hi with rfl|hi
    · exact R.step _ hn
    exact child_edge hi
  rw [← SimpleGraph.card_neighborFinset_eq_degree,he,card_insert_of_not_mem hne,hc.few_children]

theorem Coding.degree_le (hc : S.Coding R f) (a : Fin N) :
    G.degree a ≤ (S.kids (f a)).card + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,hc.few_children]
  exact (card_le_card (neighbours_sub R a)).trans (card_insert_le _ _)

theorem Coding.degree_size (hc : S.Coding R f) (a : Fin N) :
    G.degree a ≤ S.size (f a) := by
  have h : insert a (children R a) ⊆ R.branch univ a := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hi with rfl|hi
    · exact .here
    exact child_below hi
  have hn : a ∉ children R a := fun hi => (child_edge hi).ne rfl
  have he := card_le_card h
  rw [card_insert_of_not_mem hn, ← hc.branch_size,← hc.few_children a] at he
  exact (hc.degree_le a).trans he

def sprig (S : Species T) := S.root {S.root 0}
def flower (S : Species T) := S.root (S.sprig ::ₘ Multiset.replicate 7 (S.root 0))
def stem (S : Species T) : ℕ → T
  | 0 => S.flower
  | n+1 => S.root {stem S n}

theorem flower_size (S : Species T) : S.size S.flower = 10 := by
  simp [flower,sprig,S.root_size,Multiset.map_replicate]

theorem flower_children (S : Species T) : (S.kids S.flower).card = 8 := by
  simp [flower]

theorem Coding.flower_prop (hc : S.Coding R f) (ha : f a = S.flower) :
    ParentSite G a ∧ 8 ≤ G.degree a ∧ ∀ i, R.Below a i → G.degree i ≤ 10 := by
  have hx : S.sprig ∈ S.kids (f a) := by rw [ha,flower,S.kids_root];simp
  obtain ⟨x,hxa,hx'⟩ := hc.kid_vertex hx
  have hy : S.root 0 ∈ S.kids (f x) := by rw [hx',sprig,S.kids_root];simp
  obtain ⟨y,hxy,hy'⟩ := hc.kid_vertex hy
  refine ⟨⟨x,y,child_edge hxa,child_edge hxy,?_,?_,?_⟩,?_,?_⟩
  · have h := lt_trans (child_depth hxa) (child_depth hxy)
    exact fun he => (ne_of_lt h) (congrArg (Prune.rank G z) he)
  · rw [hc.degree_eq (child_iff.mp hxa).1,hx',sprig,S.kids_root];simp
  · rw [hc.degree_eq (child_iff.mp hxy).1,hy',S.kids_root];simp
  · have h := hc.kids_le_degree a
    rwa [ha,flower_children] at h
  intro i hi
  have h := (hc.degree_size i).trans (hc.le_size hi)
  rwa [ha,flower_size] at h

end RandomTree.Shapes.Species
