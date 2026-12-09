import Graceful.Star

noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function
open scoped Classical
variable {N : ℕ} {G : SimpleGraph (Fin N)} {v z w u c x : Fin N} {T : Finset (Fin N)}

theorem one_step (h : Near G 1 v x) : x = v ∨ G.Adj v x := by
  rw [Near] at h
  rcases h with h|⟨i,hi,hh⟩
  · exact Or.inl (Eq.symm (show v = x from h))
  change v = i at hi
  subst i
  exact Or.inr hh

theorem outward (R : Rooted G v) (hw : G.Adj v w) (hx : G.Adj w x) (hn : x ≠ v) :
    ¬ Near G 1 v x ∧ ∀ i, Near G 1 v i → G.Adj x i → i = w := by
  have hp := R.next hw hx hn
  constructor
  · intro h
    rcases one_step h with h|h
    · exact hn h
    exact hw.ne ((R.first h).symm.trans hp)
  intro i hi ha
  rcases R.all ha with h|h
  · exact h.symm.trans hp
  rcases one_step hi with hi|hi
  · subst i;exact (hn (h.symm.trans R.top)).elim
  exact (hn (h.symm.trans (R.first hi))).elim

theorem StarAt.extend (S : StarAt G v c u T) (ht : G.IsTree) (hu : u ∈ T)
    (a : Fin N) (ha : a ∉ S.X.pos) (hd : distLabel u a ∉ S.X.dif) :
    ∃ Y : Piece G, (∀ i ∈ Y.A, Near G 2 v i) ∧ Y.pos = insert a S.X.pos ∧
      Y.dif = insert (distLabel u a) S.X.dif := by
  obtain ⟨w,hw,hwv,hdegree,hlabel⟩ := S.branch hu
  obtain ⟨x,hx,hx'⟩ := other hdegree v
  obtain ⟨R⟩ := rooted ht v
  obtain ⟨hn,h⟩ := outward R hwv hx hx'
  have hn' : x ∉ S.X.A := fun hh => hn (S.near _ hh)
  have hprev (i) (hi : i ∈ previous G S.X.A x) : i = w :=
    h i (S.near _ (mem_inter.mp hi).1) ((G.mem_neighborFinset _ _).mp (mem_inter.mp hi).2)
  have hsymm : distLabel a u = distLabel u a := by unfold distLabel;omega
  have hc : a ∈ candidates univ {distLabel u a} ((previous G S.X.A x).image S.X.f) := by
    have hh (i) (hi : i ∈ (previous G S.X.A x).image S.X.f) : i = u := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      rw [hprev j hj,hlabel]
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_,
      fun i hi j hj _ => (hh i hi).trans (hh j hj).symm⟩
    rw [hh i hi,hsymm];simp
  have h₁ := S.X.valid.step hn' ha hc (fun i hi => by
    rw [hprev i hi,hlabel,hsymm];exact hd)
  let f := update S.X.f x a
  have h0 : f x = a := update_self _ _ _
  have he : Set.EqOn f S.X.f ↑S.X.A := h₁.agree
  have h₂ := same_length G he
  refine ⟨⟨_,f,h₁.ok⟩,?_,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact (S.near w hw).append hx
    exact (S.near i hi).incr
  · change (insert x S.X.A).image f = _
    rw [image_insert,h0,image_congr he];rfl
  change lengths G (insert x S.X.A) f = _
  apply Subset.antisymm
  · intro m hm
    obtain ⟨e,he',rfl⟩ := mem_image.mp hm
    by_cases hh : e ∈ internal G S.X.A
    · exact mem_insert_of_mem (mem_image.mpr ⟨e,hh,h₂ hh |>.symm⟩)
    exact mem_insert.mpr (Or.inl (mem_singleton.mp (h₁.dif e he' hh)))
  rw [insert_subset_iff]
  refine ⟨in_lengths (mem_insert_of_mem hw) (mem_insert_self _ _) hx ?_,?_⟩
  · rw [h0,he hw,hlabel]
  unfold Piece.dif lengths
  rw [← image_congr h₂]
  exact image_subset_image (internal_mono G (subset_insert _ _))

end RandomTree.Prune
