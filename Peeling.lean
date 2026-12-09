import Pools

/-! Removing the root or one of its leaf neighbours preserves
the two counts by which we shall recognize a large remaining tree. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {z : Fin n}

def selected (p : Fin n → Prop) : Finset (Fin n) := univ.filter p
theorem mem_selected {p : Fin n → Prop} {i} : i ∈ selected p ↔ p i := by simp [selected]

def support (G : SimpleGraph (Fin n)) (z a : Fin n) : Prop :=
  ∃ x y, G.Adj a x ∧ G.Adj x y ∧ a ≠ y ∧ G.degree x = 2 ∧ G.degree y = 1 ∧ x ≠ z ∧ y ≠ z

def tall (G : SimpleGraph (Fin n)) (z v : Fin n) : Prop :=
  8 ≤ G.degree v ∨ v = z ∧ 7 ≤ G.degree v

def affected (G : SimpleGraph (Fin n)) (k : ℕ) :=
  selected fun v => ∃ w, Near G 24 v w ∧ k < G.degree w

theorem clear_set (G : SimpleGraph (Fin n)) (k : ℕ) :
    Clean G k (univ \ affected G k) := by
  intro i hi j hj
  exact le_of_not_gt fun h => (mem_sdiff.mp hi).2 (mem_selected.mpr ⟨j,hj,h⟩)

theorem leaf_at_root (ht : G.IsTree) (hf : ¬ Fork G z)
    (hh : 2 ≤ (selected (tall G z)).card) :
    ∃ l u, G.degree l = 1 ∧ G.Adj l u ∧ (z = l ∨ z = u) ∧ G.degree z ≤ 2 := by
  have h : ∃ b, G.Adj z b ∧ 2 ≤ G.degree b := by
    by_contra! h
    have hc (v) : v = z ∨ G.degree v < 2 ∧ G.Adj z v := by
      refine propagate ht.1 (P:=fun i => i = z ∨ G.degree i < 2 ∧ G.Adj z i) z (.inl rfl) ?_ v
      rintro i j he (rfl|⟨hd,ha⟩)
      · exact .inr ⟨h _ he,he⟩
      have hp := (G.degree_pos_iff_exists_adj i).mpr ⟨z,ha.symm⟩
      exact .inl (leaf_unique (by omega : G.degree i = 1) he ha.symm)
    have hu : selected (tall G z) ⊆ {z} := by
      intro v hv
      rcases mem_selected.mp hv with h|h
      · exact mem_singleton.mpr ((hc v).resolve_right (fun h' => by have := h'.1;omega))
      exact mem_singleton.mpr h.1
    have ht' := card_le_card hu
    rw [card_singleton] at ht'
    omega
  obtain ⟨b,hb,hb'⟩ := h
  have hl (c) (hc : G.Adj z c) (hne : c ≠ b) : G.degree c = 1 := by
    have hp := (G.degree_pos_iff_exists_adj c).mpr ⟨z,hc.symm⟩
    have hd : ¬ 2 ≤ G.degree c := fun h => hf ⟨b,hb,hb',.inl ⟨c,hc,h,hne⟩⟩
    omega
  by_cases hd : G.degree z ≤ 1
  · have hp := (G.degree_pos_iff_exists_adj z).mpr ⟨b,hb⟩
    exact ⟨z,b,by omega,hb,.inl rfl,by omega⟩
  have hc : ∃ c, G.Adj z c ∧ c ≠ b := by
    by_contra! h
    have := degree_le_of_closed (S:={b}) (fun i (hi : G.Adj z i) => mem_singleton.mpr (h i hi))
    rw [card_singleton] at this
    omega
  obtain ⟨c,ha,hne⟩ := hc
  refine ⟨c,z,hl _ ha hne,ha.symm,.inr rfl,?_⟩
  apply le_trans (b:=({b,c} : Finset _).card) _ (by simp [hne.symm])
  apply degree_le_of_closed
  intro i hi
  by_cases he : i = b
  · simp [he]
  exact mem_insert_of_mem (mem_singleton.mpr (Classical.byContradiction fun hn =>
    hf ⟨b,hb,hb',.inr ⟨i,c,hi,hl i hi he,ha,hl c ha hne,hn⟩⟩))

variable {T : SimpleGraph (Fin (n+1))} {l r : Fin (n+1)} {u : Fin n}

theorem affected_remove (T : SimpleGraph (Fin (n+1))) (l : Fin (n+1)) (k : ℕ) :
    (affected (remove T l) k).card ≤ (affected T k).card := by
  have tr {i : ℕ} {v w : Fin n} (h : Near (remove T l) i v w) :
      Near T i (l.succAbove v) (l.succAbove w) := by
    induction i generalizing w with
    | zero => exact congrArg _ (show v = w from h)
    | succ i ih =>
      rw [Near] at h
      rcases h with h|⟨w',h,he⟩
      · exact (ih h).incr
      exact (ih h).append he
  rw [← card_map (f:=l.succAboveEmb)]
  apply card_le_card
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
  obtain ⟨w,hw,hk⟩ := mem_selected.mp hi
  exact mem_selected.mpr ⟨_,tr hw,hk.trans_le (by rw [degree_remove];omega)⟩

theorem tall_remove (hl : T.degree l = 1) (he : T.Adj l (l.succAbove u))
    (hd : T.degree r ≤ 2) :
    (selected (tall T r)).card ≤ (selected (tall (remove T l) u)).card := by
  rw [← card_map (f:=l.succAboveEmb) (s:=selected (tall (remove T l) u))]
  apply card_le_card
  intro v hv
  have hh : 8 ≤ T.degree v := by
    rcases mem_selected.mp hv with h|⟨rfl,h⟩
    · exact h
    omega
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq (show v ≠ l by rintro rfl; omega)
  refine mem_map.mpr ⟨i,mem_selected.mpr ?_,rfl⟩
  rw [degree_remove] at hh
  split at hh
  next h => exact .inr ⟨Fin.succAbove_right_injective (leaf_unique hl h he),by omega⟩
  exact .inl (by omega)

theorem support_remove (ht : T.IsTree) (hn : 3 < n+1)
    (hl : T.degree l = 1) (he : T.Adj l (l.succAbove u))
    (hr : r = l ∨ r = l.succAbove u) :
    (selected (support T r)).card ≤ (selected (support (remove T l) u)).card := by
  rw [← card_map (f:=l.succAboveEmb) (s:=selected (support (remove T l) u))]
  apply card_le_card
  intro v hv
  obtain ⟨x,y,hx,hy,hne,dx,dy,hxr,hyr⟩ := mem_selected.mp hv
  have hxl : x ≠ l := by rintro rfl;omega
  have hyl : y ≠ l := by
    rintro rfl
    exact hr.elim (fun hh => hyr hh.symm) (fun hh => hxr ((leaf_unique hl hy.symm he).trans hh.symm))
  have hvl : v ≠ l := by
    intro heq; subst v
    have ha : (univ : Finset (Fin (n+1))) ⊆ {l,x,y} := by
      intro i _
      refine propagate ht.1 (P:=fun j => j ∈ ({l,x,y} : Finset _)) l (by simp) ?_ i
      intro a b hab hm
      simp only [mem_insert,mem_singleton] at hm ⊢
      rcases hm with rfl|rfl|rfl
      · exact .inr (.inl (leaf_unique hl hab hx))
      · exact (two_neighbors dx hx.symm hy hne hab).imp id .inr
      exact .inr (.inl (leaf_unique dy hab hy.symm))
    have hc := card_le_card ha
    rw [card_univ,Fintype.card_fin] at hc
    have h1 := card_insert_le l ({x,y} : Finset _)
    have h2 := card_insert_le x ({y} : Finset _)
    rw [card_singleton] at h2
    omega
  have nx : ¬T.Adj l x := fun h =>
    (two_neighbors dx hx.symm hy hne h.symm).elim (fun h' => hvl h'.symm) (fun h' => hyl h'.symm)
  have ny : ¬T.Adj l y := fun h => hxl (leaf_unique dy hy.symm h.symm)
  obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hvl
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hxl
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hyl
  rw [degree_remove,if_neg nx,add_zero] at dx
  rw [degree_remove,if_neg ny,add_zero] at dy
  exact mem_map.mpr ⟨a,mem_selected.mpr ⟨i,j,hx,hy,fun h => hne (congrArg _ h),dx,dy,
    fun h => nx (h.symm ▸ he),fun h => ny (h.symm ▸ he)⟩,rfl⟩

end RandomTree.Prune
