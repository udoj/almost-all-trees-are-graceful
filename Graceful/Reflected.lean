import Graceful.Coordinates

noncomputable section
namespace RandomTree.Joint
open Finset Function Screen Placement Slot
open scoped Classical
variable {K M i w j : ℕ} {e : ℝ} {t o : Bool}

open Face
variable {N : ℕ}

def dep (u : Fin N) := min u.val (N-1-u.val)
def reflect (m d : ℕ) (o : Bool) : Fin (m+1) :=
  ⟨if o then m-d else min d m,by split <;> omega⟩

def path (K M i w j : ℕ) (o : Bool) : Triple (K+M+1) :=
  (reflect (K+M) (K+w-j) o,reflect (K+M) j (!o),reflect (K+M) (K+i-j) o)

def pick (r : Face) (z : Triple N) : Fin N :=
  match r with
  | A => z.1
  | X => z.2.1
  | Y => z.2.2

def recover (K i w : ℕ) (r : Face) (u : Fin N) : ℕ :=
  match r with
  | A => K+w-dep u
  | X => dep u
  | Y => K+i-dep u

variable (v : Valid K M i w j)
include v

theorem Valid.depth_pick (r : Face) (o : Bool) :
    dep (pick r (path K M i w j o)) = axis K i w j r := by
  have h := (v.band r).1
  cases r <;> cases o <;> simp [dep,pick,path,reflect,axis] at h ⊢ <;> omega

theorem Valid.unique (r : Face) :
    pick r (path K M i w j false) ≠ pick r (path K M i w j true) := by
  have h := (v.band r).1
  intro he
  have hv := congrArg Fin.val he
  cases r <;> simp [pick,path,reflect,axis] at hv h <;> omega

theorem Valid.recover (r : Face) (o : Bool) :
    Joint.recover K i w r (pick r (path K M i w j o)) = j := by
  have h := v.depth_pick r o
  have hw := v.jw
  have hi := v.ji
  cases r <;> simp only [Joint.recover,axis] at h ⊢ <;> omega

theorem Valid.dists (o : Bool) :
    let z := path K M i w j o
    distLabel z.2.1 z.1 = M-w ∧ distLabel z.2.1 z.2.2 = M-i := by
  have ha := (v.band A).1
  have hx := (v.band X).1
  have hy := (v.band Y).1
  have hw := v.jw
  have hi := v.ji
  cases o <;> simp [path,reflect,distLabel,axis] at ha hx hy ⊢ <;> omega

theorem Valid.good (o : Bool) (h : w ≠ i) :
    let z := path K M i w j o
    good3 K z.2.1 z.1 z.2.2 := by
  have hw := v.wi
  have hi := v.ii
  simp only [good3,edgeOK,(v.dists o).1,(v.dists o).2]
  omega

theorem Valid.decode (o : Bool) :
    let z := path K M i w j o
    i = M-distLabel z.2.1 z.2.2 ∧ w = M-distLabel z.2.1 z.1 ∧ j = dep z.2.1 := by
  have hw := v.wi
  have hi := v.ii
  refine ⟨?_,?_,(v.depth_pick X o).symm⟩
  · rw [(v.dists o).2]; omega
  rw [(v.dists o).1]; omega

theorem Valid.depths (o : Bool) (s : Role) :
    let d := Placement.depth (index (path K M i w j o) s)
    K+i ≤ 3*d ∧ d ≤ 2*(K+i) := by
  have ha := v.band A
  have hx := v.band X
  have hy := v.band Y
  have hj := v.jw
  have hw := v.wi
  have hi := v.ii
  simp only [axis] at ha hx hy
  fin_cases s
  · change K+i ≤ 3*dep (pick A (path K M i w j o)) ∧ dep (pick A (path K M i w j o)) ≤ _
    rw [v.depth_pick,axis]; omega
  · change K+i ≤ 3*dep (pick X (path K M i w j o)) ∧ dep (pick X (path K M i w j o)) ≤ _
    rw [v.depth_pick,axis]; omega
  · change K+i ≤ 3*dep (pick Y (path K M i w j o)) ∧ dep (pick Y (path K M i w j o)) ≤ _
    rw [v.depth_pick,axis]; omega
  · change K+i ≤ 3*(K+M+1-1-distLabel (path K M i w j o).1 (path K M i w j o).2.1) ∧
      K+M+1-1-distLabel (path K M i w j o).1 (path K M i w j o).2.1 ≤ _
    rw [flip_dist,(v.dists o).1]; omega
  change K+i ≤ 3*(K+M+1-1-distLabel (path K M i w j o).2.1 (path K M i w j o).2.2) ∧
    K+M+1-1-distLabel (path K M i w j o).2.1 (path K M i w j o).2.2 ≤ _
  rw [(v.dists o).2]; omega

end RandomTree.Joint

