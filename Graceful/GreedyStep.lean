import Graceful.Layout

/-! Extending a partial labelling by one prescribed vertex. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function
open scoped Classical
variable {N : ℕ} {G : SimpleGraph (Fin N)} {A B P : Finset (Fin N)} {D : Finset ℕ}
    {f g : Fin N → Fin N} {x v : Fin N}

theorem internal_mono (G : SimpleGraph (Fin N)) (h : A ⊆ B) :
    internal G A ⊆ internal G B := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ i j =>
    obtain ⟨hi,hj⟩ := mk_mem_sym2_iff.mp (mem_inter.mp he).2
    exact mem_inter.mpr ⟨(mem_inter.mp he).1,mk_mem_sym2_iff.mpr ⟨h hi,h hj⟩⟩

theorem same_length (G : SimpleGraph (Fin N)) (h : Set.EqOn g f ↑A) :
    Set.EqOn (partialLength g) (partialLength f) ↑(internal G A) := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ i j =>
    obtain ⟨hi,hj⟩ := mk_mem_sym2_iff.mp (mem_inter.mp he).2
    change distLabel (g i) (g j) = distLabel (f i) (f j)
    rw [h hi,h hj]

def previous (G : SimpleGraph (Fin N)) (A : Finset (Fin N)) (v : Fin N) :=
  A ∩ G.neighborFinset v

theorem old_or_new {e} (he : e ∈ internal G (insert v A)) :
    e ∈ internal G A ∨ ∃ i ∈ previous G A v, e = s(v,i) := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    obtain ⟨hm,hs⟩ := mem_inter.mp he
    have ha := G.mem_edgeSet.mp (mem_edgeFinset.mp hm)
    obtain ⟨hi,hj⟩ := mk_mem_sym2_iff.mp hs
    rcases mem_insert.mp hi with rfl|h₁
    · have hj' := (mem_insert.mp hj).resolve_left ha.ne.symm
      exact Or.inr ⟨_,mem_inter.mpr ⟨hj',(G.mem_neighborFinset _ _).mpr ha⟩,rfl⟩
    rcases mem_insert.mp hj with rfl|h₂
    · exact Or.inr ⟨_,mem_inter.mpr ⟨h₁,(G.mem_neighborFinset _ _).mpr ha.symm⟩,Sym2.eq_swap⟩
    exact Or.inl (mem_inter.mpr ⟨hm,mk_mem_sym2_iff.mpr ⟨h₁,h₂⟩⟩)

def candidates (P : Finset (Fin N)) (D : Finset ℕ) (B : Finset (Fin N)) :=
  P.filter fun x => (∀ y ∈ B, distLabel x y ∈ D) ∧ Set.InjOn (distLabel x) ↑B

structure Extension (G : SimpleGraph (Fin N)) (A B : Finset (Fin N))
    (f g : Fin N → Fin N) (P : Finset (Fin N)) (D : Finset ℕ) : Prop where
  sub : A ⊆ B
  ok : Valid G B g
  agree : Set.EqOn g f ↑A
  pos : ∀ v ∈ B, v ∉ A → g v ∈ P
  dif : ∀ e ∈ internal G B, e ∉ internal G A → partialLength g e ∈ D

theorem Extension.chain {C : Finset (Fin N)} {h : Fin N → Fin N}
    (h₁ : Extension G A B f g P D) (h₂ : Extension G B C g h P D) :
    Extension G A C f h P D := by
  refine ⟨h₁.sub.trans h₂.sub,h₂.ok,fun _ hi =>
    (h₂.agree (h₁.sub hi)).trans (h₁.agree hi),?_,?_⟩
  · intro i hi hn
    by_cases hh : i ∈ B
    · rw [h₂.agree hh];exact h₁.pos i hh hn
    exact h₂.pos i hi hh
  intro e he hn
  by_cases hh : e ∈ internal G B
  · rw [same_length G h₂.agree hh];exact h₁.dif e hh hn
  exact h₂.dif e he hh

theorem Valid.step (hf : Valid G A f) (hv : v ∉ A)
    (hp : x ∉ A.image f)
    (hx : x ∈ candidates P D ((previous G A v).image f))
    (hd : ∀ i ∈ previous G A v, distLabel x (f i) ∉ lengths G A f) :
    Extension G A (insert v A) f (update f v x) P D := by
  obtain ⟨hxp,hxd,hxi⟩ := mem_filter.mp hx
  let g := update f v x
  have h0 : g v = x := update_self _ _ _
  have hg : Set.EqOn g f ↑A :=
    fun i hi => update_of_ne (show i ≠ v from fun e => hv (e ▸ hi)) _ _
  have hl := same_length G hg
  have hn {i} (hi : i ∈ previous G A v) : partialLength g s(v,i) = distLabel x (f i) := by
    change distLabel (g v) (g i) = _
    rw [h0,hg (mem_inter.mp hi).1]
  have hh {e i} (he : e ∈ internal G A) (hi : i ∈ previous G A v) :
      partialLength g e ≠ partialLength g s(v,i) := by
    rw [hl he,hn hi]
    exact fun eq => hd i hi (mem_image.mpr ⟨e,he,eq⟩)
  change Extension G A (insert v A) f g P D
  refine ⟨subset_insert _ _,⟨?_,?_⟩,hg,?_,?_⟩
  · rw [coe_insert,Set.injOn_insert (show v ∉ (↑A : Set _) from hv)]
    constructor
    · intro i hi j hj he
      exact hf.inj hi hj ((hg hi).symm.trans (he.trans (hg hj)))
    rintro ⟨i,hi,he⟩
    exact hp (mem_image.mpr ⟨i,hi,(hg hi).symm.trans (he.trans h0)⟩)
  · intro e he e' he' eq
    rcases old_or_new he with he|⟨i,hi,rfl⟩ <;>
      rcases old_or_new he' with he'|⟨j,hj,rfl⟩
    · exact hf.diff he he' ((hl he).symm.trans (eq.trans (hl he')))
    · exact (hh he hj eq).elim
    · exact (hh he' hi eq.symm).elim
    rw [hn hi,hn hj] at eq
    have h := hxi (mem_image_of_mem f hi) (mem_image_of_mem f hj) eq
    rw [hf.inj (mem_inter.mp hi).1 (mem_inter.mp hj).1 h]
  · intro i hi he
    rw [(mem_insert.mp hi).resolve_right he,h0];exact hxp
  intro e he he'
  obtain ⟨i,hi,rfl⟩ := (old_or_new he).resolve_left he'
  rw [hn hi]
  exact hxd _ (mem_image_of_mem f hi)

end RandomTree.Prune
