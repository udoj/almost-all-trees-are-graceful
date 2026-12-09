import Graceful.ShapePruneDefs

/-! Delete the root when it is a leaf, or delete one leaf at the root.
The orientation and the codes away from the surviving root are unchanged. -/
noncomputable section
namespace RandomTree.Shapes.Species
open SimpleGraph Prune Finset
open scoped Classical
variable {T : Type} {S : Species T}
    {N n : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N} {R : Rooted G z}
    {H : SimpleGraph (Fin (n+1))} {l a : Fin (n+1)} {u : Fin n}

private theorem preserved_parent (P : Rooted H a) (Q : Rooted (remove H l) u)
    (ha : H.Adj l (l.succAbove u)) (hz : a = l ∨ a = l.succAbove u)
    (i : Fin n) (hi : i ≠ u) :
    P.p (l.succAbove i) = l.succAbove (Q.p i) := by
  suffices ∀ d : ℕ, ∀ j, j ≠ u → rank (remove H l) u j ≤ d →
      P.p (l.succAbove j) = l.succAbove (Q.p j) from this _ i hi le_rfl
  intro d
  induction d with
  | zero =>
    intro j hj hd
    have := Q.decrease j hj
    omega
  | succ d ih =>
    intro j hj hd
    have hstep : H.Adj (l.succAbove j) (l.succAbove (Q.p j)) := Q.step j hj
    rcases P.all hstep with h|h
    · exact h
    exfalso
    by_cases hu : Q.p j = u
    · rw [hu] at h
      rcases hz with rfl|rfl
      · rw [P.first ha] at h
        exact Fin.succAbove_ne _ _ h.symm
      rw [P.top] at h
      exact hj (Fin.succAbove_right_injective h.symm)
    have h₁ := Q.decrease j hj
    have h₂ := Q.decrease (Q.p j) hu
    rw [ih (Q.p j) hu (by omega)] at h
    rw [Fin.succAbove_right_injective h] at h₂
    omega

private theorem preserved_children (P : Rooted H a) (Q : Rooted (remove H l) u)
    (hd : H.degree l = 1) (ha : H.Adj l (l.succAbove u)) (hz : a = l ∨ a = l.succAbove u)
    (i : Fin n) (hi : a = l ∨ i ≠ u) :
    children P (l.succAbove i) = (children Q i).map l.succAboveEmb := by
  ext v
  rw [children,mem_filter,mem_map]
  constructor
  · rintro ⟨_,hv,hp⟩
    have hl : v ≠ l := by
      rintro rfl
      have he := P.step v hv
      rw [hp] at he
      exact hi.elim (fun h => hv h.symm)
        (fun h => h (Fin.succAbove_right_injective (leaf_unique hd he ha)))
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hl
    have hj : j ≠ u := by
      rintro rfl
      rcases hz with rfl|rfl
      · rw [P.first ha] at hp
        exact Fin.succAbove_ne _ i hp.symm
      exact hv rfl
    rw [preserved_parent P Q ha hz j hj] at hp
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj,Fin.succAbove_right_injective hp⟩,rfl⟩
  rintro ⟨j,hj,rfl⟩
  obtain ⟨_,hn,hp⟩ := mem_filter.mp hj
  change l.succAbove j ∈ _ ∧ l.succAbove j ≠ _ ∧ P.p (l.succAbove j) = _
  refine ⟨mem_univ _,?_,?_⟩
  · rcases hz with rfl|rfl
    · exact Fin.succAbove_ne _ _
    exact fun he => hn (Fin.succAbove_right_injective he)
  rw [preserved_parent P Q ha hz j hn,hp]

private theorem root_neighbors (P : Rooted G z) :
    children P z = G.neighborFinset z := by
  ext i
  simp only [children,mem_filter,mem_univ,true_and,mem_neighborFinset]
  constructor
  · rintro ⟨hn,hp⟩
    rw [← hp]
    exact (P.step i hn).symm
  exact fun he => ⟨he.ne.symm,P.first he⟩

private theorem leaf_code {f : Fin N → T} (hc : S.Coding R f)
    {v : Fin N} (hv : G.Adj z v) (hd : G.degree v = 1) :
    f v = S.root 0 := by
  have he : children R v = ∅ := by
    rw [eq_empty_iff_forall_not_mem]
    intro j hj
    obtain ⟨_,hn,hp⟩ := mem_filter.mp hj
    have h := R.step j hn
    rw [hp] at h
    exact hn (leaf_unique hd h.symm hv.symm)
  apply S.kids.injective
  rw [hc v,he,S.kids_root]
  rfl

/-- If the root is a leaf, a failure to prescribe zero passes to the
unique child. The other vertex codes alone determine that child's tree. -/
private theorem unary_drop (ht : G.IsTree) {f : Fin N → T}
    (hc : ∀ v, v ≠ z → S.kids (f v) = (children R v).val.map f)
    (hd : G.degree z = 1) (hn : ¬ CoversFrom G z N)
    {b : Fin N} (ha : G.Adj z b) :
    S.Bad (f b) := by
  cases N with
  | zero => exact Fin.elim0 z
  | succ n =>
    obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq ha.ne.symm
    have hs := tree_remove ht hd ha
    obtain ⟨Q⟩ := rooted hs u
    refine ⟨n,remove G z,u,hs,⟨Q,f ∘ z.succAbove,?_,rfl⟩,fun h => hn (Prune.lift ha h).2⟩
    intro i
    change S.kids (f (z.succAbove i)) = _
    rw [hc _ (z.succAbove_ne i),
      preserved_children R Q hd ha (Or.inl rfl) i (Or.inl rfl),Finset.map_val,Multiset.map_map]
    rfl

private theorem fork_drop (ht : G.IsTree) {f : Fin N → T}
    (hc : S.Coding R f) (hn : ¬ CoversFrom G z N)
    {c b : Fin N} (ha : G.Adj z c) (hd : G.degree c = 1)
    (hb : G.Adj z b) (hne : c ≠ b) (hs : G.degree z = 2) :
    S.Bad (f b) := by
  cases N with
  | zero => exact Fin.elim0 z
  | succ n =>
    obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq ha.ne
    obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq hne.symm
    have ht' := tree_remove ht hd ha.symm
    obtain ⟨Q⟩ := rooted ht' u
    have hd' : (remove G c).degree u = 1 := by
      rw [degree_remove,if_pos ha.symm] at hs
      omega
    refine unary_drop (R:=Q) (f:=f ∘ c.succAbove) ht' ?_ hd'
      (fun h => hn (Prune.lift ha.symm h).1) (b:=v) hb
    intro i hi
    change S.kids (f (c.succAbove i)) = _
    rw [hc _,preserved_children R Q hd ha.symm (Or.inr rfl) i (Or.inr hi),
      Finset.map_val,Multiset.map_map]
    rfl


private theorem covers_star_centre (ht : G.Connected)
    (h : ¬ ∃ b, G.Adj z b ∧ 2 ≤ G.degree b) : CoversFrom G z N := by
  have adjacent (v : Fin N) : v = z ∨ G.Adj z v := by
    refine propagate (P := fun i => i = z ∨ G.Adj z i) ht z (Or.inl rfl) ?_ v
    intro i j hij hi
    rcases hi with rfl | hi
    · exact Or.inr hij
    · have h₁ := (G.degree_pos_iff_exists_adj i).mpr ⟨z,hi.symm⟩
      have h₂ : ¬ 2 ≤ G.degree i := fun hd => h ⟨i,hi,hd⟩
      exact Or.inl (leaf_unique (by omega) hij hi.symm)
  cases N with
  | zero => exact Fin.elim0 z
  | succ n =>
    let f : Equiv.Perm (Fin (n+1)) := Equiv.swap z 0
    have hz : f z = 0 := Equiv.swap_apply_left _ _
    refine ⟨f,by simp [hz],?_⟩
    intro d hd hn
    let v := f.symm ⟨d,hn⟩
    have hv : f v = ⟨d,hn⟩ := f.apply_symm_apply _
    have hvz : v ≠ z := by
      intro he
      rw [he,hz] at hv
      have hval := congrArg Fin.val hv
      change 0 = d at hval
      omega
    refine ⟨z,v,(adjacent v).resolve_left hvz,?_⟩
    rw [hz,hv]
    simp [distLabel]

variable (S)

/-- At a root outside the initial configuration there is at most one
non-leaf child. If it exists, there is at most one additional leaf. -/
theorem bad_step {x : T} (h : S.Bad x) :
    S.Block x ∨ (∃ y, S.Bad y ∧ x = S.root {y}) ∨
    (∃ y, S.Bad y ∧ x = S.root {S.root 0, y}) := by
  obtain ⟨N,G,z,ht,⟨R,f,hc,rfl⟩,hn⟩ := h
  by_cases hF : Fork G z
  · exact Or.inl ⟨N,G,z,ht,⟨R,f,hc,rfl⟩,hF,hn⟩
  right
  have hr : S.kids (f z) = (G.neighborFinset z).val.map f := by
    rw [hc z,root_neighbors R]
  by_cases hu : ∃ b, G.Adj z b ∧ 2 ≤ G.degree b
  · obtain ⟨b,hb,hd⟩ := hu
    have hleaf (i) (hi : G.Adj z i) (hne : i ≠ b) : G.degree i = 1 := by
      have h₁ : ¬ 2 ≤ G.degree i := fun hh => hF ⟨b,hb,hd,Or.inl ⟨i,hi,hh,hne⟩⟩
      have h₂ := (G.degree_pos_iff_exists_adj i).mpr ⟨z,hi.symm⟩
      omega
    by_cases he : ∃ i, G.Adj z i ∧ i ≠ b
    · obtain ⟨c,ha,hne⟩ := he
      have hl := hleaf c ha hne
      have hs : G.neighborFinset z = {c,b} := by
        ext i
        rw [mem_neighborFinset,mem_insert,mem_singleton]
        constructor
        · intro hi
          by_cases hii : i = b
          · exact Or.inr hii
          exact Or.inl (Classical.byContradiction fun h' =>
            hF ⟨b,hb,hd,Or.inr ⟨i,c,hi,hleaf i hi hii,ha,hl,h'⟩⟩)
        rintro (rfl|rfl) <;> assumption
      have htwo : G.degree z = 2 := by rw [← card_neighborFinset_eq_degree,hs];simp [hne]
      refine Or.inr ⟨f b,fork_drop ht hc hn ha hl hb hne htwo,?_⟩
      apply S.kids.injective
      rw [hr,hs,insert_val_of_not_mem (by simpa using hne),Multiset.map_cons,
        leaf_code hc ha hl,S.kids_root]
      rfl
    have hs : G.neighborFinset z = {b} := by
      ext i
      rw [mem_neighborFinset,mem_singleton]
      exact ⟨fun hi => Classical.byContradiction fun h' => he ⟨i,hi,h'⟩,fun hi => hi.symm ▸ hb⟩
    have hone : G.degree z = 1 := by rw [← card_neighborFinset_eq_degree,hs,card_singleton]
    refine Or.inl ⟨f b,unary_drop (R:=R) ht (fun i _ => hc i) hone hn hb,?_⟩
    apply S.kids.injective
    rw [hr,hs,S.kids_root]
    rfl
  exact (hn (covers_star_centre ht.isConnected hu)).elim

end RandomTree.Shapes.Species
