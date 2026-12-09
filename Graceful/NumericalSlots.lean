import Graceful.RequestBound

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

variable {d x y : ℕ} {S : Finset ℕ} {F : ℕ → Slots m}

def lab (m i : ℕ) : Label m := ⟨min i m,by omega⟩
def site (b : Bool) (x : Label m) : Slot (m+1) := if b then pos x else parent x
theorem lab_val (hx : x ≤ m) : (lab m x).val = x := min_eq_left hx
theorem lab_same (x : Label m) : lab m x.val = x := Fin.ext (lab_val (by omega))

theorem at_site (b : Bool) (x : Label m) : atSlot m (site b x) = (false,x) := by
  cases b <;> rfl
theorem at_diff (hd : d ≤ m) : atSlot m (diff d) = (true,lab m d) := by
  simp [atSlot,draw,Nat.lt_succ_of_le hd,lab,min_eq_left hd]

theorem valid_site (b : Bool) (x : Label m) (h : x.val ≤ L ∨ m-x.val ≤ L) :
    validAt K L (site b x) := by
  rw [validAt,at_site]
  refine ⟨by cases b <;> trivial,Or.inl rfl,?_⟩
  simp [Placement.depth]; omega

theorem valid_diff (hd : 1 ≤ d) (ho : 10*d ≤ 9*m) (hk : 10*K ≤ m) :
    validAt (m:=m) K m (diff d) := by
  have hm : d ≤ m := by omega
  rw [validAt,at_diff hm]
  simp [inRange,live,Placement.depth,lab_val hm];omega

theorem thin.site (h : thin S F r) (b : Bool) {f : ℕ → Label m} (hi : Set.InjOn f (↑S)) :
    thin S (fun i => Insert.insert (Supply.site b (f i)) (F i)) (r+1) := by
  apply h.insert
  intro i h1 j h2 he
  dsimp only at he
  rw [at_site,at_site,Prod.mk.injEq] at he
  exact hi h1 h2 he.2

theorem thin.diff (h : thin S F r) {f : ℕ → ℕ} (hb : ∀ i ∈ S, f i ≤ m)
    (hi : Set.InjOn f (↑S)) :
    thin S (fun i => Insert.insert (Slot.diff (f i)) (F i)) (r+1) := by
  apply h.insert
  intro i h1 j h2 he
  dsimp only at he
  rw [at_diff (hb i h1),at_diff (hb j h2),Prod.mk.injEq] at he
  apply hi h1 h2
  simpa only [lab_val (hb i h1),lab_val (hb j h2)] using congrArg Fin.val he.2

theorem thin.num (h : thin S F r) (b : Bool) {f : ℕ → ℕ}
    (hb : ∀ i ∈ S, f i ≤ m) (hi : Set.InjOn f (↑S)) :
    thin S (fun i => Insert.insert (Supply.site b (lab m (f i))) (F i)) (r+1) := by
  refine h.site b ?_
  intro i h1 j h2 he
  exact hi h1 h2 (by
    simpa only [lab_val (hb i h1),lab_val (hb j h2)] using congrArg Fin.val he)

end RandomTree.Supply
