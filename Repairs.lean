import Move

noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G S : SimpleGraph (Fin n)} {z x y : Fin n}

def excess (G : SimpleGraph (Fin n)) := ∑ v, (G.degree v - 7)
def defect (G : SimpleGraph (Fin n)) := min (middles G).card (excess G)
def simpleFamily (G : SimpleGraph (Fin n)) :=
  (∀ v, G.degree v ≤ 7) ∨ middles G = ∅

theorem excess_le (G : SimpleGraph (Fin n)) : excess G ≤ mass G 7 := by
  unfold excess mass heavy
  rw [sum_filter]
  apply sum_le_sum
  intro v _
  split <;> omega

private theorem descend (f : SimpleGraph (Fin n) → ℕ) (P : SimpleGraph (Fin n) → Prop)
    (step : ∀ T, T.IsTree → ¬P T → ∃ S z x y, Move T S z x y ∧ f S < f T)
    (ht : G.IsTree) :
    ∃ S : SimpleGraph (Fin n), S.IsTree ∧ P S ∧ (G.edgeFinset \ S.edgeFinset).card ≤ f G := by
  suffices ∀ m, ∀ T, T.IsTree → f T = m →
      ∃ S : SimpleGraph (Fin n), S.IsTree ∧ P S ∧ (T.edgeFinset \ S.edgeFinset).card ≤ m from
    this _ G ht rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro T ht' hm
    by_cases hp : P T
    · exact ⟨T,ht',hp,by simp⟩
    obtain ⟨S,z,x,y,h,hf⟩ := step T ht' hp
    obtain ⟨U,hu,hp',hd⟩ := ih _ (hf.trans_eq hm) _ h.tree rfl
    exact ⟨U,hu,hp',(h.cost U).trans (by omega)⟩

theorem trim_high (ht : G.IsTree) :
    ∃ S : SimpleGraph (Fin n), S.IsTree ∧ (∀ v, S.degree v ≤ 7) ∧
      (G.edgeFinset \ S.edgeFinset).card ≤ excess G := by
  refine descend excess (fun T => ∀ v, T.degree v ≤ 7) ?_ ht
  intro T hT h
  obtain ⟨v,hv⟩ := not_forall.mp h
  obtain ⟨R⟩ := rooted hT v
  obtain ⟨o,_,ho⟩ := R.last (univ_nonempty_iff.mpr ⟨v⟩)
  have hlow : T.degree o ≤ 1 := by
    simpa using degree_le_of_closed (G:=T) (a:=o) (S:={R.p o})
      (fun w hw => mem_singleton.mpr (ho w (mem_univ _) hw))
  have hne : v ≠ o := by rintro rfl;omega
  obtain ⟨U⟩ := rooted hT o
  have hy : ∃ y, T.Adj v y ∧ y ≠ U.p v := by
    by_contra! H
    have hh := degree_le_of_closed (G:=T) (a:=v) (S:={U.p v})
      (fun w hw => mem_singleton.mpr (H w hw))
    rw [card_singleton] at hh
    omega
  obtain ⟨w,hw,hn⟩ := hy
  have hp := (U.all hw).resolve_left (Ne.symm hn)
  have hw' : w ≠ o := by rintro rfl;exact hne (hp.symm.trans U.top)
  have hr := reattach hT U hne hw' hp
  let S := moved T o v w
  refine ⟨S,o,v,w,hr,?_⟩
  change (∑ i, (S.degree i - 7)) < ∑ i, (T.degree i - 7)
  refine sum_lt_sum ?_ ⟨v,mem_univ _,?_⟩
  · intro i _
    by_cases hi : i = o
    · subst i;have hh : S.degree o = T.degree o + 1 := hr.gain;omega
    by_cases hi' : i = v
    · subst i;have hh : S.degree v + 1 = T.degree v := hr.loss;omega
    exact le_of_eq (congrArg (fun d => d-7) (hr.rest _ hi hi'))
  have hh : S.degree v + 1 = T.degree v := hr.loss
  omega

theorem middle_iff : x ∈ middles G ↔ G.degree x = 2 ∧ ∃ y, G.Adj x y ∧ G.degree y = 1 := by
  rw [middles,mem_selected]
  constructor
  · rintro ⟨v,w,_,h,_,hd,hw⟩
    exact ⟨hd,w,h,hw⟩
  rintro ⟨hd,y,ha,hy⟩
  by_contra h
  have h1 := degree_le_of_closed (G:=G) (a:=x) (S:={y}) (fun i hi =>
    mem_singleton.mpr (of_not_not fun h' => h ⟨i,y,hi.symm,ha,h',hd,hy⟩))
  rw [card_singleton] at h1
  omega

theorem base_degree (ht : G.IsTree) (hn : 4 ≤ n)
    (hx : G.Adj z x) (hy : G.Adj x y) (hne : z ≠ y)
    (dx : G.degree x = 2) (dy : G.degree y = 1) : 2 ≤ G.degree z := by
  by_contra! hh
  have hz := (G.degree_pos_iff_exists_adj _).mpr ⟨x,hx⟩
  have dz : G.degree z = 1 := by omega
  have ha : (univ : Finset (Fin n)) ⊆ {z,x,y} := by
    intro i _
    refine propagate ht.1 (P:=fun j => j ∈ ({z,x,y} : Finset _)) z (by simp) ?_ i
    intro a b hab hm
    simp only [mem_insert,mem_singleton] at hm ⊢
    rcases hm with rfl|rfl|rfl
    · exact .inr (.inl (leaf_unique dz hab hx))
    · exact (two_neighbors dx hx.symm hy hne hab).imp id .inr
    exact .inr (.inl (leaf_unique dy hab hy.symm))
  have hc := card_le_card ha
  rw [card_univ,Fintype.card_fin] at hc
  have h1 := card_insert_le z ({x,y} : Finset _)
  have h2 := card_insert_le x ({y} : Finset _)
  rw [card_singleton] at h2
  omega

theorem trim_middle (ht : G.IsTree) (hn : 4 ≤ n) :
    ∃ S : SimpleGraph (Fin n), S.IsTree ∧ middles S = ∅ ∧
      (G.edgeFinset \ S.edgeFinset).card ≤ (middles G).card := by
  refine descend (fun T => (middles T).card) (fun T => middles T = ∅) ?_ ht
  intro T hT h
  obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr h
  obtain ⟨o,w,hx,hy,hne,dx,dy⟩ := mem_selected.mp hu
  have ho := base_degree hT hn hx hy hne dx dy
  obtain ⟨R⟩ := rooted hT o
  have hr := reattach hT R hx.ne.symm hne.symm (R.next hx hy hne.symm)
  let S := moved T o u w
  have gain : S.degree o = T.degree o + 1 := hr.gain
  have loss : S.degree u + 1 = T.degree u := hr.loss
  have hs : S.edgeFinset = insert s(o,w) (T.edgeFinset.erase s(u,w)) := hr.edges
  have h₂ : S.Adj o u := by
    apply S.mem_edgeSet.mp
    apply mem_edgeFinset.mp
    rw [hs]
    exact mem_insert_of_mem (mem_erase.mpr ⟨by simp [Sym2.eq_iff,hx.ne,hne],
      mem_edgeFinset.mpr (T.mem_edgeSet.mpr hx)⟩)
  refine ⟨S,o,u,w,hr,?_⟩
  apply card_lt_card
  refine ⟨?_,fun he => ?_⟩
  · intro i hi
    obtain ⟨di,j,hij,dj⟩ := middle_iff.mp hi
    have io : i ≠ o := by rintro rfl;omega
    have iu : i ≠ u := by rintro rfl;omega
    have jo : j ≠ o := by rintro rfl;omega
    have ju : j ≠ u := by
      rintro rfl
      exact io (leaf_unique (by omega : S.degree j = 1) hij.symm h₂.symm)
    have ha := mem_edgeFinset.mpr (S.mem_edgeSet.mpr hij)
    rw [hs] at ha
    have hh := (mem_insert.mp ha).resolve_left (by simp [Sym2.eq_iff,io,jo])
    exact middle_iff.mpr ⟨(hr.rest i io iu).symm.trans di,j,
      T.mem_edgeSet.mp (mem_edgeFinset.mp (mem_erase.mp hh).2),(hr.rest j jo ju).symm.trans dj⟩
  have hd : S.degree u = 2 := (middle_iff.mp (he hu)).1
  omega

theorem nearby (ht : G.IsTree) (hn : 4 ≤ n) :
    ∃ S : SimpleGraph (Fin n), S.IsTree ∧ simpleFamily S ∧
      (G.edgeFinset \ S.edgeFinset).card ≤ defect G := by
  by_cases h : (middles G).card ≤ excess G
  · obtain ⟨S,hs,hp,hd⟩ := trim_middle ht hn
    exact ⟨S,hs,.inr hp,by simpa [defect,min_eq_left h] using hd⟩
  obtain ⟨S,hs,hp,hd⟩ := trim_high ht
  exact ⟨S,hs,.inl hp,by simpa [defect,min_eq_right (le_of_not_ge h)] using hd⟩

end RandomTree.Prune
