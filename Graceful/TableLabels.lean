import Graceful.TableCounts

noncomputable section
namespace RandomTree.Prune.Periodic
open Finset Function Pendant.Table
open scoped Classical
variable {N n : ℕ} {z : Fin N} {p : Bool}

def value (z : Fin N) (p : Bool) (a : EndSlot) : Fin N :=
  let x := (label p (N-1:ℕ) a).toNat
  if h : x < N then ⟨x,h⟩ else z

theorem as_int (z : Fin N) (p : Bool) {a : EndSlot}
    (hm : 128*n+100 ≤ N) (ha : Inside n a) :
    ((value z p a).val : ℤ) = label p (N-1:ℕ) a := by
  obtain ⟨hl,hu⟩ := label_range p (N-1) n a (by omega) ha
  have hx : (label p (N-1:ℕ) a).toNat < N := by omega
  simp [value,hx,Int.toNat_of_nonneg hl]

theorem value_inj {a a' : EndSlot} (hm : 128*n+100 ≤ N)
    (ha : Inside n a) (ha' : Inside n a') (he : value z p a = value z p a') : a = a' := by
  apply label_inj p (N-1) n _ _ (by omega) ha ha'
  rw [← as_int z p hm ha,← as_int z p hm ha',he]

theorem central_exclusion (z : Fin N) (p : Bool) {a : EndSlot}
    (hm : 128*n+100 ≤ N) (ha : Inside n a) : value z p a ∉ middle N := by
  intro h
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp h).2
  have he := as_int z p hm ha
  unfold Inside at ha
  cases ht : a.1 <;> cases p <;> simp only [label,Pendant.Table.shift,ht,if_true,if_false,
    Bool.false_eq_true] at he <;> omega

theorem earlier (z : Fin N) (p : Bool) {a : EndSlot} (hm : 128*n+100 ≤ N) (ha : Inside n a)
    (hf : a ≠ L 1) :
    (value z p a).val ∉ Prune.slots N (if p then 2 else 1) := by
  have hx := as_int z p hm ha
  have he := initial_disjoint p (N-1) n a (by omega) ha hf
  cases p <;> simp only [Prune.slots,if_true,Bool.false_eq_true,if_false,mem_insert,
    mem_singleton,show (2:ℕ) ≠ 1 by decide] at he ⊢ <;> omega

theorem inside (i : Entry n) :
    Inside n (hub i) ∧ Inside n (endpt i) := inside_block _ _ _ i.1.isLt

theorem exact_gap (z : Fin N) (p : Bool) (hm : 128*n+100 ≤ N) (i : Entry n) :
    distLabel (value z p (hub i)) (value z p (endpt i)) = N-1-offset i := by
  have h := (offset_bounds i).2
  unfold distLabel
  rw [as_int z p hm (inside i).1,as_int z p hm (inside i).2]
  exact length_formula p (N-1) i.1 i.2 (show offset i ≤ N-1 by omega)

theorem make (z : Fin N) (p : Bool) (hn : 0 < n) (hm : 128*n+100 ≤ N) :
    ∃ P : StarList N (Entry n),
      (∀ i, P.C i = value z p (hub i)) ∧ (∀ i, P.T i = value z p (endpt i)) := by
  obtain ⟨b,hb,he,hu⟩ := exception hn
  let c := fun i : Entry n => value z p (hub i)
  let t := fun i : Entry n => value z p (endpt i)
  suffices h : ∀ v, (univ.filter fun i => c i = v).card ≤ 8 by
    refine ⟨⟨c,t,first hn,b,hb,congrArg (value z p) he,?_,?_,?_,h⟩,fun _ => rfl,fun _ => rfl⟩
    · exact fun i j h' => hu i j (value_inj hm (inside i).2 (inside j).1 h')
    · exact fun i j h' => end_inj (value_inj hm (inside i).2 (inside j).2 h')
    intro i j h'
    change distLabel (c i) (t i) = distLabel (c j) (t j) at h'
    unfold c t at h'
    rw [exact_gap z p hm i,exact_gap z p hm j] at h'
    exact offset_inj (by have := offset_bounds i;have := offset_bounds j;omega)
  intro v
  rcases (univ.filter fun i => c i = v).eq_empty_or_nonempty with h|⟨j,hj⟩
  · rw [h,card_empty];omega
  apply le_trans _ (capacity n (hub j))
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,value_inj hm (inside i).1 (inside j).1
    ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)⟩

end RandomTree.Prune.Periodic
