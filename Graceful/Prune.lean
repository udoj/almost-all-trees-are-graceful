import Graceful.Leaves

/-! Delete a leaf while keeping a standard finite vertex set. -/

noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function
open scoped Classical

variable {N : ℕ} {G : SimpleGraph (Fin N)} {a b c : Fin N}

theorem propagate (h : G.Connected) {P : Fin N → Prop} (x : Fin N) (hx : P x)
    (hs : ∀ i j, G.Adj i j → P i → P j) (y : Fin N) : P y := by
  obtain ⟨p⟩ := h x y
  clear h
  induction p with
  | nil => exact hx
  | cons ha _ ih => exact ih (hs _ _ ha hx)

theorem leaf_unique (hd : G.degree a = 1) (hab : G.Adj a b) (hac : G.Adj a c) :
    b = c := by
  obtain ⟨v,hv⟩ := card_eq_one.mp (show (G.neighborFinset a).card = 1 from hd)
  rw [← G.mem_neighborFinset,hv,mem_singleton] at hab hac
  exact hab.trans hac.symm

theorem degree_le_of_closed {S : Finset (Fin N)} (hs : ∀ b, G.Adj a b → b ∈ S) :
    G.degree a ≤ S.card :=
  card_le_card (show G.neighborFinset a ⊆ S from fun i hi => hs i ((G.mem_neighborFinset a _).mp hi))

variable {n : ℕ} {T : SimpleGraph (Fin (n+1))} {l : Fin (n+1)} {u : Fin n}

def remove (T : SimpleGraph (Fin (n+1))) (l : Fin (n+1)) := T.comap l.succAbove

def others (l : Fin (n+1)) : Fin n ≃ {v // v ≠ l} :=
  Equiv.ofBijective (fun i => ⟨l.succAbove i,l.succAbove_ne i⟩)
    ⟨fun _ _ h => Fin.succAbove_right_injective (congrArg Subtype.val h), by
      intro j
      obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq j.property
      exact ⟨i,Subtype.ext hi⟩⟩

theorem lift (ha : T.Adj l (l.succAbove u)) (h : CoversFrom (remove T l) u n) :
    CoversFrom T (l.succAbove u) (n+1) ∧ CoversFrom T l (n+1) := by
  obtain ⟨f,hf,hg⟩ := h
  apply restore (r:=others l u) ha
  refine ⟨(others l).symm.trans f,?_,?_⟩
  · change (f ((others l).symm (others l u))).val = 0
    rwa [Equiv.symm_apply_apply]
  intro d hd hu
  obtain ⟨i,j,hij,he⟩ := hg d hd hu
  refine ⟨others l i,others l j,hij,?_⟩
  change distLabel (f ((others l).symm (others l i))) (f ((others l).symm (others l j))) = d
  rwa [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem degree_remove (T : SimpleGraph (Fin (n+1))) (l : Fin (n+1)) (i : Fin n) :
    T.degree (l.succAbove i) = (remove T l).degree i +
      if T.Adj l (l.succAbove i) then 1 else 0 := by
  simp only [← card_neighborFinset_eq_degree,neighborFinset_eq_filter,card_filter]
  rw [Fin.sum_univ_succAbove _ l,add_comm]
  simp only [remove,comap_adj]
  by_cases h : T.Adj l (l.succAbove i)
  · simp [h,h.symm]
  simp [h,show ¬ T.Adj (l.succAbove i) l from fun e => h e.symm]

theorem tree_remove (ht : T.IsTree) (hd : T.degree l = 1) (ha : T.Adj l (l.succAbove u)) :
    (remove T l).IsTree := by
  let f : Fin (n+1) → Fin n := fun i =>
    if h : i = l then u else (others l).symm ⟨i,h⟩
  have hf (i : Fin n) : f (l.succAbove i) = i := by
    rw [show f (l.succAbove i) = (others l).symm (others l i) from dif_neg (l.succAbove_ne i)]
    exact (others l).symm_apply_apply i
  have he (i j) (h : T.Adj i j) : (remove T l).Reachable (f i) (f j) := by
    by_cases hi : i = l
    · subst i
      rw [leaf_unique hd h ha,hf,show f l = u from dif_pos rfl]
    by_cases hj : j = l
    · subst j
      rw [leaf_unique hd h.symm ha,hf,show f l = u from dif_pos rfl]
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hi
    obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq hj
    rw [hf,hf]
    exact (show (remove T l).Adj a b from h).reachable
  haveI : Nonempty (Fin n) := ⟨u⟩
  refine ⟨⟨?_⟩,?_⟩
  · intro i j
    have hh : (remove T l).Reachable (f (l.succAbove i)) (f (l.succAbove j)) :=
      propagate ht.1 (P:=fun x => (remove T l).Reachable (f (l.succAbove i)) (f x))
        (l.succAbove i) (Reachable.refl _) (fun x y hxy hx => hx.trans (he x y hxy)) _
    rwa [hf,hf] at hh
  intro i p hp
  let g : remove T l →g T := ⟨l.succAbove,fun h => h⟩
  exact ht.2 (p.map g) (Walk.IsCycle.map (f:=g) Fin.succAbove_right_injective hp)

end RandomTree.Prune
