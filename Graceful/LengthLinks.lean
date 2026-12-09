import Graceful.Columns

noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Slot
open scoped Classical
variable {N d e s : ℕ} {hn : 0 < N}

theorem bridge_samples (hN : 1000 ≤ N) (hd : Ordinary N d) (he : Ordinary N e) :
    Samples hn (bridge N d e) := by
  unfold Ordinary at hd he
  let s := fun t : Row N => 47*N/100+t.val
  have hi (c : ℕ) (hc : 100*c ≤ 40*N) : Injective (fun t => s t-c) := by
    intro t u h
    apply Fin.ext
    dsimp [s] at h
    omega
  have hh (c : ℕ) (t : Row N) : s t-c < N := by dsimp [s];omega
  have hl := ((light_empty hn).dist (hh e) (hi e he.2)).dist (hh d) (hi d hd.2)
  have hs : Injective s := fun _ _ h => Fin.ext (Nat.add_left_cancel h)
  refine ⟨_,(hl.dist (f:=s) (by intro t;dsimp [s];omega) hs).weaken (l:=5) (by decide),
    fun t => ⟨⟨s t,by dsimp [Pivot,s];constructor <;> omega,rfl⟩,?_,?_⟩⟩
  · simp [Safe,s];omega
  simp [Coherent,tint]

theorem shift_samples (hN : 1000 ≤ N) (hd : Ordinary N d) (hs : Pivot N s) :
    Samples hn (shift N d s) := by
  unfold Ordinary at hd
  unfold Pivot at hs
  let a := fun t : Row N => (⟨N/8+t.val,by omega⟩ : Fin N)
  let x := fun t : Row N => (⟨(a t).val+d,by dsimp [a];omega⟩ : Fin N)
  let y := fun t : Row N => (⟨(a t).val+s,by dsimp [a];omega⟩ : Fin N)
  have ha : Injective a := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  have hx : Injective x := fun _ _ h => ha (Fin.ext (Nat.add_right_cancel (congrArg Fin.val h)))
  have hy : Injective y := fun _ _ h => ha (Fin.ext (Nat.add_right_cancel (congrArg Fin.val h)))
  refine ⟨_,((((light_empty hn).loc hy).loc hx).par ha).weaken (l:=5) (by decide),?_⟩
  intro t
  have h₁ : a t ≠ x t := by simp [Fin.ext_iff,x];omega
  have h₂ : a t ≠ y t := by simp [Fin.ext_iff,y];omega
  have h₃ : x t ≠ y t := by simp [Fin.ext_iff,x,y];omega
  have h₄ : distLabel (a t) (x t) = d := by dsimp [distLabel,x];omega
  have h₅ : distLabel (a t) (y t) = s := by dsimp [distLabel,y];omega
  have h₆ : distLabel (x t) (y t) = s-d := by dsimp [distLabel,x,y];omega
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · simp [h₃]
  · have h := difference_switch (a t) (x t) (y t)
    rw [h₄,h₅,h₆] at h
    simp [bag,h₃]
    convert h using 1
    ac_rfl
  · simp [Safe,x,y,a];omega
  simp [Coherent,draw,tint,h₁,h₂,Ne.symm h₁,Ne.symm h₂]

theorem private_samples (hN : 1000 ≤ N) : Samples hn (privatePath (N:=N)) := by
  let a := fun t : Row N => (⟨N/5+t.val,by omega⟩ : Fin N)
  let x := fun t : Row N => (⟨2*N/5+2*t.val,by omega⟩ : Fin N)
  let y := fun t : Row N => (⟨7*N/10+3*t.val,by omega⟩ : Fin N)
  let d := fun t => distLabel (a t) (x t)
  let e := fun t => distLabel (x t) (y t)
  have ha : Injective a := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  have hx : Injective x := by
    intro t u h
    simp [x,Fin.ext_iff] at h
    exact Fin.ext (by omega)
  have hy : Injective y := by
    intro t u h
    simp [y,Fin.ext_iff] at h
    exact Fin.ext (by omega)
  have hd : Injective d := by
    intro t u h
    dsimp [d,distLabel,x,a] at h
    exact Fin.ext (by omega)
  have he : Injective e := by
    intro t u h
    dsimp [e,distLabel,x,y] at h
    exact Fin.ext (by omega)
  have hl := ((light_empty hn).dist (fun t => (Placement.length (x t) (y t)).isLt) he).dist
    (fun t => (Placement.length (a t) (x t)).isLt) hd
  refine ⟨_,((hl.loc hy).loc hx).par ha,?_⟩
  intro t
  have h₁ : a t ≠ x t := by simp [Fin.ext_iff,a,x];omega
  have h₂ : a t ≠ y t := by simp [Fin.ext_iff,a,y];omega
  have h₃ : x t ≠ y t := by simp [Fin.ext_iff,x,y];omega
  have h₄ : d t ≠ e t := by dsimp [d,e,distLabel,x,y,a];omega
  change privatePath {parent (a t), pos (x t), pos (y t), diff (d t), diff (e t)} ∧ _
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · simp [h₃,h₄]
  · simp [bag,h₃,h₄]
    convert Tiled.path (a t) (x t) (y t) using 1
    unfold pathBag
    dsimp [d,e]
    ac_rfl
  · refine ⟨entry (a t,x t,y t),?_,?_⟩
    · intro i
      fin_cases i <;> simp [entry,part,role,d,e]
    simp [bag,h₃,h₄,Fin.sum_univ_succ,entry]
    dsimp [d,e]
  · simp [Ordinary,d,e,distLabel,x,y,a];omega
  · simp [Safe,Placement.length,distLabel,x,y,a];omega
  simp [Coherent,draw,tint,h₁,h₂,Ne.symm h₁,Ne.symm h₂]

end RandomTree.Reserve
