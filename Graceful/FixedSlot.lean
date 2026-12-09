import Graceful.Thinning

/-! Private paths through a fixed parent or position, and the first
edge when the last edge has already been chosen. -/
noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Slot
open scoped Classical
variable {N : ℕ} {hn : 0 < N}

def Zone (N d : ℕ) := 12*N ≤ 100*d ∧ 100*d ≤ 34*N

structure Ray (a : Fin N) where
  move : ℕ → Fin N
  near : ∀ d, Zone N d → N ≤ 10*(move d).val ∧ 10*(move d).val ≤ 9*N
  first : ∀ d, Zone N d → distLabel a (move d) = d
  other : ∀ d e, Zone N d → Zone N e → e ≤ d → distLabel (move d) (move e) = d-e

theorem ray (hN : 1000 ≤ N) (a : Fin N) : Nonempty (Ray a) := by
  by_cases ha : 2*a.val ≤ N
  · let f : ℕ → Fin N := fun d => if h : a.val+d < N then ⟨a.val+d,h⟩ else a
    have hg (d) (hd : Zone N d) : (f d).val = a.val+d := by
      unfold Zone at hd
      simp [f,show a.val+d < N by omega]
    refine ⟨⟨f,?_,?_,?_⟩⟩
    · intro d hd;rw [hg d hd];unfold Zone at hd;omega
    · intro d hd;unfold distLabel;rw [hg d hd];omega
    intro d e hd he hh;unfold distLabel;rw [hg d hd,hg e he];omega
  let f : ℕ → Fin N := fun d => ⟨a.val-d,by omega⟩
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro d hd;dsimp [f];unfold Zone at hd;omega
  · intro d hd;dsimp [distLabel,f];unfold Zone at hd;omega
  intro d e hd he hh;dsimp [distLabel,f];unfold Zone at hd he;omega

def fixedSlot (i : Slot N) (Z : Finset (Slot N)) :=
  Z.card = 4 ∧ Tiled (unitSlot i + bag Z) ∧ ∀ u ∈ Z, eligible u

def firstEdge (x : Fin N) (Z : Finset (Slot N)) :=
  ∃ a, ∃ d, Ordinary N d ∧ distLabel a x = d ∧ Z = {parent a,diff d}

theorem edge_samples (hN : 1000 ≤ N) (x : Fin N) : Samples hn (firstEdge x) := by
  obtain ⟨R⟩ := ray hN x
  let d := fun t : Row N => N/5+t.val
  have hz (t) : Zone N (d t) := by unfold Zone d;omega
  have hi : Injective d := fun _ _ he => Fin.ext (Nat.add_left_cancel he)
  have hh (t) : distLabel x (R.move (d t)) = d t := R.first _ (hz t)
  have hu : Injective (fun t => R.move (d t)) := by
    intro t u he
    apply hi
    dsimp only at he
    rw [← hh t,← hh u,he]
  have hl := (light_empty hn).dist (f:=d) (by intro t;unfold d;omega) hi
  refine ⟨_,(hl.par hu).weaken (l:=5) (by decide),?_⟩
  intro t
  have ht := R.near _ (hz t)
  refine ⟨⟨R.move (d t),d t,by unfold Ordinary d;omega,
    (dist_symm _ _).trans (hh t),rfl⟩,?_,?_⟩
  · have := hz t
    unfold Zone at this
    simp [Safe];omega
  simp [Coherent,draw,tint]

theorem fixed_samples (hN : 1000 ≤ N) (a : Fin N) (b : Bool) :
    Samples hn (fixedSlot (point b a)) := by
  obtain ⟨R⟩ := ray hN a
  let d := fun t : Row N => 29*N/100+2*t.val
  let e := fun t : Row N => 13*N/100+t.val
  let g := fun t => d t-e t
  let x := fun t => R.move (d t)
  let y := fun t => R.move (e t)
  have hd (t) : Zone N (d t) := by unfold Zone d;omega
  have he (t) : Zone N (e t) := by unfold Zone e;omega
  have hg (t) : Zone N (g t) := by unfold Zone g e d;omega
  have ho (t) : e t < d t := by dsimp [d,e];omega
  have hi : Injective d := by intro t u h;unfold d at h;exact Fin.ext (by omega)
  have hj : Injective e := fun _ _ h => Fin.ext (Nat.add_left_cancel h)
  have hk : Injective g := by intro t u h;unfold g d e at h;exact Fin.ext (by omega)
  have hu (t) : distLabel a (x t) = d t := R.first _ (hd t)
  have hv (t) : distLabel a (y t) = e t := R.first _ (he t)
  have hw (t) : distLabel (x t) (y t) = g t := R.other _ _ (hd t) (he t) (ho t).le
  have hx : Injective x := by intro t u h;apply hi;rw [← hu t,← hu u,h]
  have hy : Injective y := by intro t u h;apply hj;rw [← hv t,← hv u,h]
  have hn' (t) : x t ≠ y t := by
    intro h
    have hh := hu t
    rw [h,hv] at hh
    exact (ho t).ne hh
  have hz (v) (h : Zone N v) : v < N := by unfold Zone at h;omega
  have hc (t) : Safe (pos (x t)) ∧ Safe (pos (y t)) :=
    ⟨R.near _ (hd t),R.near _ (he t)⟩
  cases b
  · have hl := (((light_empty hn).dist (fun t => hz _ (hg t)) hk).dist
      (fun t => hz _ (hd t)) hi).loc hy
    refine ⟨_,(hl.loc hx).weaken (l:=5) (by decide),?_⟩
    intro t
    have hd' := hd t
    have hg' := hg t
    have he' := he t
    unfold Zone at hd' hg' he'
    have hdg : d t ≠ g t := by dsimp [g];omega
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · simp [hn' t,hdg]
    · have hh := Tiled.path a (x t) (y t)
      rw [pathBag,hu,hw] at hh
      simp [bag,point,hn' t,hdg]
      convert hh using 1
      ac_rfl
    · simp [eligible,Ordinary];omega
    · have hh := hc t
      simp [Safe] at hh ⊢
      omega
    simp [Coherent,tint]
  have hl := (((light_empty hn).dist (fun t => hz _ (he t)) hj).dist
    (fun t => hz _ (hd t)) hi).loc hy
  refine ⟨_,(hl.par hx).weaken (l:=5) (by decide),?_⟩
  intro t
  have hd' := hd t
  have he' := he t
  unfold Zone at hd' he'
  have hde := (ho t).ne'
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · simp [hde]
  · have hh := Tiled.path (x t) a (y t)
    rw [pathBag,dist_symm (x t) a,hu,hv] at hh
    simp [bag,point,hde]
    convert hh using 1
    ac_rfl
  · simp [eligible,Ordinary];omega
  · have hh := hc t
    simp [Safe] at hh ⊢
    omega
  simp [Coherent,draw,tint,hn' t,Ne.symm (hn' t)]

end RandomTree.Reserve
