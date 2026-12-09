import Graceful.RegionCounts
import Graceful.RegionDegrees

noncomputable section
namespace RandomTree.Shapes.Species
open Finset Filter SimpleGraph Prune
open scoped Classical Topology
variable {T : Type} {S : Species T} {N : ℕ} {G : SimpleGraph (Fin N)} {z a b v : Fin N}
    {R : Rooted G z} {f : Fin N → T} {L : ℕ}

/-- In a fringe copy of the pattern, the selected centre supplies a
pendant path and at least eight incident edges. A stem of length n
keeps its entire n-neighbourhood in the copy. -/
theorem Coding.find_centre (hc : S.Coding R f) (n : ℕ) (u : Fin N)
    (hu : f u = S.stem n) :
    ∃ a, R.Below u a ∧ ParentSite G a ∧ 8 ≤ G.degree a ∧
      (∀ i, Near G n a i → R.Below u i) ∧
      ∀ i, R.Below u i → G.degree i ≤ 10 := by
  induction n generalizing u with
  | zero =>
    obtain ⟨hp,hd,hb⟩ := hc.flower_prop (a:=u) (by rwa [stem] at hu)
    refine ⟨u,.here,hp,hd,?_,hb⟩
    intro i h
    change u = i at h
    subst i
    exact .here
  | succ n ih =>
    have hh : S.kids (f u) = {S.stem n} := by rw [hu,stem,S.kids_root]
    obtain ⟨v,hv,hv'⟩ := hc.kid_vertex (show S.stem n ∈ S.kids (f u) by rw [hh];simp)
    have hv₁ := child_below hv
    have hv₂ := (child_iff.mp hv).2
    obtain ⟨a,ha,hp,hd,hnear,hb⟩ := ih v hv'
    refine ⟨a,hv₁.trans ha,hp,hd,?_,?_⟩
    · intro i hi
      rw [Near] at hi
      rcases hi with hi|⟨j,hj,he⟩
      · exact hv₁.trans (hnear i hi)
      by_cases h : R.Below v i
      · exact hv₁.trans h
      have h' := ((hnear _ hj).boundary he h).2.trans hv₂
      subst i
      exact .here
    intro i hi
    rcases hi.child with rfl|⟨j,hn,hj,hji⟩
    · have h := hc.degree_le i
      rw [hh,Multiset.card_singleton] at h
      omega
    have h : (children R u).card ≤ 1 := by rw [← hc.few_children,hh,Multiset.card_singleton]
    have he := card_le_one.mp h _ (child_iff.mpr ⟨hn,hj⟩) _ hv
    exact hb _ (he ▸ hji)

/-- Disjoint fringe copies give separated sites. Only roots lying in
the available forest are used. -/
theorem Coding.site_pool (hc : S.Coding R f) {k : ℕ} (hk : 10 ≤ k) (L : ℕ) :
    ∃ A ⊆ S.outside R f L, Separated G z k A ∧
      (∀ a ∈ A, ParentSite G a ∧ 8 ≤ G.degree a) ∧
      S.hits (S.stem 12) (f z) + (S.outside R f L).card ≤ A.card + N := by
  let W := S.outside R f L
  let U := univ.filter fun i => f i = S.stem 12
  let B := U ∩ W
  have h (u) (hu : u ∈ B) := hc.find_centre 12 u (mem_filter.mp (mem_inter.mp hu).1).2
  haveI : Nonempty (Fin N) := ⟨z⟩
  choose! c hc₁ hc₂ hc₃ hc₄ hc₅ using h
  have same (u) (hu : u ∈ B) (v) (hv : v ∈ B) (h : Near G 12 (c u) (c v)) : u = v := by
    have he : f u = f v := (mem_filter.mp (mem_inter.mp hu).1).2.trans
      (mem_filter.mp (mem_inter.mp hv).1).2.symm
    exact hc.equal_roots (hc₄ u hu _ h) (hc₁ v hv) he
  refine ⟨B.image c,?_,⟨?_,?_,?_⟩,?_,?_⟩
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact outside_lower (mem_inter.mp hu).2 (hc₁ u hu)
  · intro i hi he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    have h' := (hc₄ u hu _ he.symm).dep
    rw [root_depth] at h'
    have hd := outside_deep (mem_inter.mp hu).2
    omega
  · intro i hi j hj he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    exact congrArg c (same u hu v hv he)
  · intro i hi j hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact (hc₅ _ hu _ (hc₄ _ hu j hj)).trans hk
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    exact ⟨hc₂ _ hu,hc₃ _ hu⟩
  have hinj : Set.InjOn c (↑B : Set (Fin N)) := by
    intro i hi j hj he
    exact same _ hi _ hj (by rw [he];exact Near.refl _)
  rw [card_image_of_injOn hinj,hc.hits_count]
  have hun : (U ∪ W).card ≤ N := by simpa using card_le_univ (U ∪ W)
  have he := card_union_add_card_inter U W
  change U.card + W.card ≤ (U ∩ W).card + N
  omega

/-- The fixed twenty-two vertex pattern yields enough parent and star
sites in the region selected by the delayed stopping rule. -/
theorem region_sites (S : Species T) :
    ∀ {N : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N} {x : T} {k L b r : ℕ},
      G.IsTree → S.Represents G z x → 10 ≤ k → S.delay L 3 x ≤ b →
      r + 2*b ≤ S.hits (S.stem 12) x →
      ∃ (W : Finset (Fin N)) (D : Sites G z k r b),
        Region G z W L k ∧ N-W.card ≤ b ∧ D.parents ⊆ W := by
  rintro N G z x k L b r ht ⟨R,f,hc,rfl⟩ hk hL hh
  let W := S.outside R f L
  have hW : N-W.card ≤ b := (hc.visit_bound ht L).trans hL
  obtain ⟨A,ha,hs,hp,hc'⟩ := hc.site_pool hk L
  have hsize : r+b ≤ A.card := by unfold W at hW;omega
  obtain ⟨P,hP,hP'⟩ := exists_subset_card_eq (show r ≤ A.card by omega)
  have hu : b ≤ (A \ P).card := by
    have := card_sdiff_add_card_eq_card hP
    omega
  obtain ⟨Q,hQ,hQ'⟩ := exists_subset_card_eq hu
  have hQ₁ : Q ⊆ A := hQ.trans sdiff_subset
  have hd : Disjoint P Q := disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp (hQ hj)).2 hi)
  let D : Sites G z k r b := ⟨P,Q,hP',hQ',hd,fun i hi => (hp i (hP hi)).1,
    fun i hi => (hp i (hQ₁ hi)).2,hs.mono (union_subset hP hQ₁)⟩
  exact ⟨W,D,hc.make_region ht L k,hW,hP.trans ha⟩

end RandomTree.Shapes.Species

