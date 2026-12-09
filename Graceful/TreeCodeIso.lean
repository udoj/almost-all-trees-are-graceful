import Graceful.TreeCodeBranch

noncomputable section
namespace RandomTree.Shapes
open Finset Function SimpleGraph Prune
open scoped Classical
variable {T : Type} {N : ℕ} {G H : SimpleGraph (Fin N)} {z u a b : Fin N}
    {S : Species T} {R : Rooted G z} {Q : Rooted H u} {f g : Fin N → T}

/-- The child fibres over each code have the same cardinality. -/
theorem align {α β : Type} {A : Finset α} {B : Finset β} (h : α → T) (k : β → T)
    (he : A.val.map h = B.val.map k) :
    ∃ e : ↥A ≃ ↥B, ∀ i, k (e i).val = h i.val := by
  let H : ↥A → T := fun i => h i.val
  let K : ↥B → T := fun i => k i.val
  have hy : A.val.attach.map H = B.val.attach.map K := by
    change Multiset.map (h ∘ Subtype.val) _ = Multiset.map (k ∘ Subtype.val) _
    rwa [← Multiset.map_map,← Multiset.map_map, Multiset.attach_map_val,Multiset.attach_map_val]
  have hf (c : T) : Fintype.card {x // H x = c} = Fintype.card {y // K y = c} := by
    have hh := congrArg (Multiset.count c) hy
    rw [Multiset.count_map,Multiset.count_map] at hh
    rw [Fintype.card_subtype,Fintype.card_subtype,univ_eq_attach,univ_eq_attach]
    simp only [eq_comm (a:=c)] at hh
    exact hh
  let e (c : T) := Fintype.equivOfCardEq (hf c)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

theorem adj_iff (R : Rooted G z) (i j : Fin N) :
    G.Adj i j ↔ i ≠ j ∧ (R.p i = j ∨ R.p j = i) := by
  refine ⟨fun h => ⟨h.ne,R.all h⟩,?_⟩
  rintro ⟨hn,h|h⟩
  · have hi : i ≠ z := fun hi => hn (by rw [hi] at h ⊢; exact R.top.symm.trans h)
    exact h ▸ R.step i hi
  have hj : j ≠ z := fun hj => hn.symm (by rw [hj] at h ⊢; exact R.top.symm.trans h)
  exact h ▸ (R.step j hj).symm

namespace Species
variable (hf : S.Coding R f) (hg : S.Coding Q g)
include hf hg

private theorem choose_step :
    ∃ step : Fin N → Fin N → Fin N → Fin N, ∀ i j, f i = g j →
      (∀ a ∈ children R i, step i j a ∈ children Q j ∧ g (step i j a) = f a) ∧
      Set.InjOn (step i j) ↑(children R i) := by
  suffices ∀ i j, ∃ y : Fin N → Fin N, f i = g j →
      (∀ a ∈ children R i, y a ∈ children Q j ∧ g (y a) = f a) ∧
      Set.InjOn y ↑(children R i) by
    choose F hF using this
    exact ⟨F,hF⟩
  intro i j
  by_cases hij : f i = g j
  · have h : (children R i).val.map f = (children Q j).val.map g := by rw [←hf,←hg,hij]
    obtain ⟨e,he⟩ := align f g h
    refine ⟨fun a => if h : a ∈ children R i then (e ⟨a,h⟩).val else u, fun _ => ⟨?_,?_⟩⟩
    · intro a ha
      simp only [dif_pos ha]
      exact ⟨(e ⟨a,ha⟩).property, he ⟨a,ha⟩⟩
    intro a ha b hb hh
    simp only [dif_pos (show a ∈ children R i from ha),dif_pos (show b ∈ children R i from hb)] at hh
    exact congrArg Subtype.val (e.injective (Subtype.ext hh))
  exact ⟨id,fun h => (hij h).elim⟩

omit hf hg in
private def descend (R : Rooted G z) (u : Fin N) (step : Fin N → Fin N → Fin N → Fin N)
    (i : Fin N) : Fin N :=
  if _h : i = z then u else step (R.p i) (descend R u step (R.p i)) i
termination_by rank G z i
decreasing_by exact R.decrease i _h

theorem Coding.iso_of_eq (h : f z = g u) : ∃ e : G ≃g H, e z = u := by
  obtain ⟨step,hs⟩ := choose_step hf hg
  let d := descend R u step
  have dz : d z = u := by unfold d;rw [descend, dif_pos rfl]
  have de (i) (hi : i ≠ z) : d i = step (R.p i) (d (R.p i)) i := by
    unfold d; rw [descend,dif_neg hi]
  have eq (i : Fin N) : f i = g (d i) := by
    induction i using (measure (rank G z)).wf.induction with
    | h i ih =>
      by_cases hi : i = z
      · rw [hi,dz,h]
      have he := ih (R.p i) (R.decrease i hi)
      rw [de i hi]
      exact ((hs _ _ he).1 i (child_iff.mpr ⟨hi,rfl⟩)).2.symm
  have dh (i) (hi : i ≠ z) : d i ≠ u ∧ Q.p (d i) = d (R.p i) := by
    rw [de i hi]
    exact child_iff.mp ((hs _ _ (eq (R.p i))).1 i (child_iff.mpr ⟨hi,rfl⟩)).1
  have dp (i) : Q.p (d i) = d (R.p i) := by
    by_cases hi : i = z
    · rw [hi,R.top,dz,Q.top]
    exact (dh i hi).2
  have inj : Injective d := by
    intro i
    induction i using (measure (rank G z)).wf.induction with
    | h i ih =>
      intro j hij
      by_cases hi : i = z
      · rw [hi,dz] at hij
        exact hi.trans (of_not_not fun hj => (dh j hj).1 hij.symm).symm
      have hj : j ≠ z := fun hh => (dh i hi).1 (hij.trans ((congrArg d hh).trans dz))
      have hp := ih (R.p i) (R.decrease i hi) (a₂:=R.p j)
        (by rw [←dp,←dp,hij])
      rw [de i hi,de j hj,←hp] at hij
      exact (hs _ _ (eq (R.p i))).2 (child_iff.mpr ⟨hi,rfl⟩)
        (child_iff.mpr ⟨hj,hp.symm⟩) hij
  let e := Equiv.ofBijective d ((Fintype.bijective_iff_injective_and_card d).mpr ⟨inj,rfl⟩)
  refine ⟨⟨e,?_⟩,dz⟩
  intro i j
  change H.Adj (d i) (d j) ↔ G.Adj i j
  simp only [adj_iff Q,adj_iff R,dp,ne_eq,inj.eq_iff]
omit hf hg in
theorem parent_iso (R : Rooted G z) (Q : Rooted H u)
    (e : G ≃g H) (he : e z = u) (i : Fin N) :
    Q.p (e i) = e (R.p i) := by
  induction i using (measure (rank G z)).wf.induction with
  | h i ih =>
    by_cases hi : i = z
    · rw [hi,R.top,he,Q.top]
    have h₁ := R.decrease i hi
    have ha := e.map_adj_iff.mpr (R.step i hi)
    refine (Q.all ha).resolve_right ?_
    intro hp
    have h₂ := e.injective ((ih (R.p i) h₁).symm.trans hp)
    by_cases hh : R.p i = z
    · rw [hh,R.top] at h₂;exact hi h₂.symm
    have h₃ := R.decrease (R.p i) hh
    rw [h₂] at h₃
    exact (lt_asymm h₁ h₃)

theorem Coding.eq_of_iso (e : G ≃g H) (he : e z = u) (i : Fin N) :
    f i = g (e i) := by
  induction i using (measure (fun i => S.size (f i))).wf.induction with
  | h i ih =>
    apply S.kids.injective
    have hx : children Q (e i) = (children R i).map e.toEquiv.toEmbedding := by
      ext j
      obtain ⟨a,rfl⟩ := e.surjective j
      rw [mem_map_equiv]
      change e a ∈ children Q (e i) ↔ e.toEquiv.symm (e.toEquiv a) ∈ children R i
      rw [e.toEquiv.symm_apply_apply,child_iff,child_iff,parent_iso R Q e he]
      simp only [←he,ne_eq,e.injective.eq_iff]
    rw [hf,hg,hx,Finset.map_val,Multiset.map_map]
    apply Multiset.map_congr rfl
    intro j hj
    exact ih j (S.smaller (by rw [hf]; exact Multiset.mem_map_of_mem _ hj))

omit hf hg in
theorem represents_iff {x y : T} (hx : S.Represents G z x) (hy : S.Represents H u y) :
    x = y ↔ ∃ e : G ≃g H, e z = u := by
  obtain ⟨R,f,hf,rfl⟩ := hx
  obtain ⟨Q,g,hg,rfl⟩ := hy
  refine ⟨fun h => hf.iso_of_eq hg h,?_⟩
  rintro ⟨e,he⟩
  simpa only [he] using hf.eq_of_iso hg e he z

end Species
end RandomTree.Shapes
