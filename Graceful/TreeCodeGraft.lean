import Graceful.TreeCodeBranch

/-! Realisation of a code by a finite parent function. -/
noncomputable section
namespace RandomTree.Shapes
open Finset Function SimpleGraph Prune
open scoped Classical
variable {T : Type} {N : ℕ} {G H : SimpleGraph (Fin N)} {z u a b : Fin N}
    {S : Species T} {R : Rooted G z} {Q : Rooted H u} {f g : Fin N → T}

namespace Species
variable {V W : Type} [Fintype V] [Fintype W]

def offspring (v : V) (p : V → V) (i : V) := univ.filter fun j => j ≠ v ∧ p j = i

structure System (S : Species T) (x : T) (v : V) (p : V → V) (f : V → T) : Prop where
  top : p v = v
  code : f v = x
  recurs : ∀ i, S.kids (f i) = (offspring v p i).val.map f
  count : Fintype.card V = S.size x

def HasSystem (S : Species T) (x : T) :=
  ∃ (V : Type) (_ : Fintype V) (v : V) (p : V → V) (f : V → T), S.System x v p f

theorem system_leaf (S : Species T) : S.HasSystem (S.root 0) := by
  refine ⟨Unit,inferInstance,(),id,fun _ => S.root 0,rfl,rfl,?_,?_⟩
  · rintro ⟨⟩
    have h : offspring () id () = ∅ := by ext i;cases i;simp [offspring]
    simp [h]
  simp [S.root_size]

def graftParent (v : V) (p : V → V) (w : W) (q : W → W) : V ⊕ W → V ⊕ W
  | .inl a => .inl (p a)
  | .inr b => if b = w then .inl v else .inr (q b)

theorem left_offspring (v : V) (p : V → V) (w : W) (q : W → W) (i : V) :
    offspring (.inl v) (graftParent v p w q) (.inl i) =
      (offspring v p i).disjSum (if i = v then {w} else ∅) := by
  ext j
  rcases j with a|b
  · rw [inl_mem_disjSum]
    simp [offspring,graftParent]
  rw [inr_mem_disjSum]
  by_cases hi : i = v <;> by_cases hb : b = w <;>
    simp [offspring,graftParent,hi,hb,Ne.symm]

theorem right_offspring (v : V) (p : V → V) (w : W) (q : W → W) (i : W) :
    offspring (.inl v) (graftParent v p w q) (.inr i) =
      (∅ : Finset V).disjSum (offspring w q i) := by
  ext j
  rcases j with a|b
  · rw [inl_mem_disjSum]
    simp [offspring,graftParent]
  rw [inr_mem_disjSum]
  by_cases hb : b = w <;> simp [offspring,graftParent,hb]

theorem system_pair {v : V} {w : W} {p : V → V} {q : W → W} {f : V → T} {g : W → T}
    {m : Multiset T} {a : T} (h : S.System (S.root m) v p f) (h' : S.System a w q g) :
    S.HasSystem (S.root (a ::ₘ m)) := by
  let F : V ⊕ W → T := Sum.elim (fun i => if i = v then S.root (a ::ₘ m) else f i) g
  refine ⟨V ⊕ W,inferInstance,.inl v,graftParent v p w q,F,?_,?_,?_,?_⟩
  · simp [graftParent,h.top]
  · simp [F]
  · intro i
    rcases i with i|i
    · have hl : (offspring v p i).val.map (F ∘ Sum.inl) = (offspring v p i).val.map f := by
        refine Multiset.map_congr rfl ?_
        intro j hj
        have hj' : j ∈ offspring v p i := hj
        simp [F,(mem_filter.mp hj').2.1]
      rw [left_offspring,val_disjSum]
      unfold Multiset.disjSum
      rw [Multiset.map_add,Multiset.map_map,hl,← h.recurs,Multiset.map_map]
      by_cases hi : i = v
      · subst i
        simp [F,h.code,h'.code,add_comm]
        rw [add_comm,Multiset.singleton_add]
      simp [hi,F]
    rw [right_offspring,empty_disjSum,Finset.map_val,Multiset.map_map]
    exact h'.recurs i
  rw [Fintype.card_sum,h.count,h'.count,S.root_size,S.root_size,Multiset.map_cons,Multiset.sum_cons]
  omega

theorem has_system (S : Species T) (x : T) : S.HasSystem x := by
  induction x using (measure S.size).wf.induction with
  | h x ih =>
    have hx : ∀ a ∈ S.kids x, S.HasSystem a := fun _ ha => ih _ (S.smaller ha)
    suffices ∀ m : Multiset T, (∀ a ∈ m, S.HasSystem a) → S.HasSystem (S.root m) by
      simpa using this _ hx
    intro m
    induction m using Multiset.induction_on with
    | empty => exact fun _ => S.system_leaf
    | cons a m ih' =>
      intro hm
      obtain ⟨V,iV,v,p,f,h⟩ := ih' (fun b hb => hm b (Multiset.mem_cons_of_mem hb))
      obtain ⟨W,iW,w,q,g,h'⟩ := hm a (Multiset.mem_cons_self ..)
      exact system_pair h h'

theorem change_ground {v : V} {p : V → V} {f : V → T}
    {x : T} (h : S.System x v p f) (e : V ≃ W) :
    S.System x (e v) (e ∘ p ∘ e.symm) (f ∘ e.symm) := by
  refine ⟨by simp [h.top],by simp [h.code],?_,(Fintype.card_congr e).symm.trans h.count⟩
  intro i
  obtain ⟨i,rfl⟩ := e.surjective i
  have he : offspring (e v) (e ∘ p ∘ e.symm) (e i) =
      (offspring v p i).map e.toEmbedding := by
    ext j
    obtain ⟨a,rfl⟩ := e.surjective j
    rw [mem_map_equiv]
    simp [offspring]
  rw [he,Finset.map_val,Multiset.map_map,comp_apply,e.symm_apply_apply,h.recurs]
  exact Multiset.map_congr rfl (by intro a _;simp)

end Species
end RandomTree.Shapes
