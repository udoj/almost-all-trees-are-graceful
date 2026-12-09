import Graceful.PairGeometry

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

def labelLinks (U : Slots m) (k : ℕ) :=
  ∀ b (a c : Label m), a ≠ c → Reserve.Central c → links U k (site b a) (site b c)

variable (z : Size m K q ξ p)
include z

theorem Size.ordered (b : Bool) {a c : Label m} (hac : a.val < c.val)
    (h : Reserve.Central a ∨ Reserve.Central c) : Risk p K q ξ 1
      (fun U => links U (count m q) (site b a) (site b c)) := by
  have hm := z.N
  obtain ⟨R⟩ := Reserve.reflection (by omega) hac h
  let n := (m+1)/100
  have hn : 0 < n := by unfold n;omega
  let row := fun i => (⟨min i (n-1),by omega⟩ : Reserve.Row (m+1))
  let S := range n
  have hv (i : ℕ) (hi : i ∈ S) : (row i).val = i :=
    min_eq_left (Nat.le_sub_one_of_lt (mem_range.mp hi))
  have hr : Set.InjOn row (↑S) := by
    intro i hi j hj he
    rw [← hv i hi,← hv j hj,he]
  let X := R.x ∘ row
  let Y := R.y ∘ row
  let F := fun i => labelTest b a (X i) (Y i)
  have hal (i : ℕ) : Aligned a c (X i) (Y i) :=
    aligned hac (R.eqn _) (R.inside _) (R.order _)
  have ht : Requests K m 4 S F := by
    refine ⟨by have := z.upper; omega,by decide,?_,
      fun i _ => (valid_labelTest (hal i) z.upper b).1,
      fun i _ => (valid_labelTest (hal i) z.upper b).2⟩
    have hd : Set.InjOn (fun i => if b then distLabel a (Y i) else distLabel (X i) (Y i)) (↑S) := by
      intro i hi j hj he
      cases b
      · exact hr hi hj (R.he he)
      exact hr hi hj (R.hf he)
    have h1 := (thin_empty (m:=m) S).diff (by
      intro i _
      split <;> exact Nat.le_of_lt_succ (Placement.length _ _).isLt) hd
    have h2 := h1.diff (f:=fun i => distLabel a (X i))
      (fun i _ => Nat.le_of_lt_succ (Placement.length _ _).isLt)
      (fun _ hi _ hj he => hr hi hj (R.hd he))
    have h3 := h2.site true (f:=Y) (fun _ hi _ hj he => hr hi hj (R.hy he))
    exact h3.site (!b) (f:=X) (fun _ hi _ hj he => hr hi hj (R.hx he))
  refine (z.enough ht (by rw [show S = range n from rfl,card_range];unfold n;omega)).weaken ?_
  intro V hV
  letI : Nonempty (Reserve.Row (m+1)) := ⟨row 0⟩
  refine count_links (S:=kept S F V) (by omega)
    (fun v => (invFun R.x (if b then v.1 else v.2.1)).val) ?_
  intro ha hc t htt
  obtain ⟨hi,hf⟩ := mem_filter.mp htt
  obtain ⟨e,e',h1,h2,h3,h4,h5,h6⟩ := pair_from_labels (hal t) ha hc hf
  refine ⟨e,e',h1,h2,h3,h4,h5,?_⟩
  dsimp only
  rw [h6,show X t = R.x (row t) from rfl,leftInverse_invFun R.hx]
  exact hv t hi

theorem Size.labels :
    Risk (m:=m) p K q ξ (2*((m+1)*(m+1))*1) (fun U => labelLinks U (count m q)) := by
  let F := fun b (a c : Label m) (U : Slots m) =>
    a ≠ c → Reserve.Central c → links U (count m q) (site b a) (site b c)
  have hh (b : Bool) (a c : Label m) : Risk p K q ξ 1 (F b a c) := by
    by_cases h : a ≠ c ∧ Reserve.Central c
    · have hn : a.val ≠ c.val := fun he => h.1 (Fin.ext he)
      rcases lt_or_gt_of_ne hn with hl|hl
      · exact (z.ordered b hl (.inr h.2)).weaken fun _ hh _ _ => hh
      exact (z.ordered b hl (.inl h.2)).weaken fun _ hh _ _ =>
        hh.reverse (by cases b <;> rfl)
    exact Risk.trivial fun _ h1 h2 => (h ⟨h1,h2⟩).elim
  have hr := Risk.all (I:=Bool × Label m × Label m) (F:=fun i => F i.1 i.2.1 i.2.2)
    (fun i => hh _ _ _)
  simp only [Label,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hr
  exact hr.weaken fun _ h b a c => h (b,a,c)

end RandomTree.Supply
