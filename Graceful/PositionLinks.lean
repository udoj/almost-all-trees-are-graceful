import Graceful.Columns

/-! Use one side of the midpoint for the first label. Choose the size
of its displacement so the second label always stays on the same
side of the smaller endpoint. This makes every column injective. -/
noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Slot
open scoped Classical
variable {N : ℕ} {hn : 0 < N} {a c : Fin N}

structure Reflection (a c : Fin N) where
  x : Row N → Fin N
  y : Row N → Fin N
  hx : Injective x
  hy : Injective y
  hd : Injective (fun t => distLabel a (x t))
  he : Injective (fun t => distLabel (x t) (y t))
  hf : Injective (fun t => distLabel a (y t))
  eqn : ∀ t, a.val+c.val = (x t).val+(y t).val
  inside : ∀ t, N ≤ 10*(y t).val ∧ 10*(x t).val ≤ 9*N
  order : ∀ t, (y t).val < (x t).val ∧ a.val < (x t).val ∧ (y t).val ≠ a.val

theorem reflection (hN : 1000 ≤ N) (hac : a.val < c.val) (hm : Central a ∨ Central c) :
    Nonempty (Reflection a c) := by
  unfold Central at hm
  let b := if 10*(c.val-a.val) < N then N/16 else 0
  have hb : b ≤ N/16 := by unfold b;split <;> omega
  let x := fun t : Row N => (⟨(a.val+c.val+1)/2+b+1+t.val,by omega⟩ : Fin N)
  let y := fun t : Row N => (⟨(a.val+c.val)/2-(b+1+t.val),by omega⟩ : Fin N)
  refine ⟨⟨x,y,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro t u h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  · intro t u h
    have he := congrArg Fin.val h
    dsimp [y] at he
    exact Fin.ext (by omega)
  · intro t u h
    dsimp [distLabel,x] at h
    exact Fin.ext (by omega)
  · intro t u h
    dsimp [distLabel,x,y] at h
    exact Fin.ext (by omega)
  · intro t u h
    dsimp [distLabel,y,b] at h
    split at h <;> exact Fin.ext (by omega)
  · intro t;dsimp [x,y];omega
  · intro t;dsimp [x,y];constructor <;> omega
  · intro t;dsimp [x,y,b];split <;> omega

theorem link_samples (hN : 1000 ≤ N) (b : Bool) (hac : a.val < c.val)
    (hm : Central a ∨ Central c) : Samples hn (link b a c) := by
  obtain ⟨R⟩ := reflection hN hac hm
  let x := R.x
  let y := R.y
  let d := fun t => distLabel a (x t)
  let e := fun t => distLabel (x t) (y t)
  let f := fun t => distLabel a (y t)
  have heq : ∀ t, a.val+c.val = (x t).val+(y t).val := R.eqn
  have hin : ∀ t, N ≤ 10*(y t).val ∧ 10*(x t).val ≤ 9*N := R.inside
  have hor : ∀ t, (y t).val < (x t).val ∧ a.val < (x t).val ∧ (y t).val ≠ a.val := R.order
  have hd (t) : d t < N := (Placement.length a (x t)).isLt
  have he (t) : e t < N := (Placement.length (x t) (y t)).isLt
  have hf (t) : f t < N := (Placement.length a (y t)).isLt
  cases b
  · have hl := (((light_empty hn).dist he R.he).dist hd R.hd).loc R.hy
    refine ⟨_,(hl.loc R.hx).weaken (l:=5) (by decide),?_⟩
    intro t
    have ht := hor t
    have hv := hin t
    have h₁ : x t ≠ y t := by simp only [ne_eq,Fin.ext_iff];omega
    have h₂ : d t ≠ e t := by dsimp [d,e,distLabel];omega
    change link false a c {pos (x t),pos (y t),diff (d t),diff (e t)} ∧
      (∀ i ∈ ({pos (x t),pos (y t),diff (d t),diff (e t)} : Finset (Slot N)), Safe i) ∧ _
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · simp [h₁,h₂]
    · simp [bag,point,h₁,h₂]
      convert parent_switch a c (x t) (y t) (heq t) using 1
      dsimp [d,e]
      ac_rfl
    · simp [Safe,d,e,distLabel];omega
    simp [Coherent,tint]
  · have hl := (((light_empty hn).dist hf R.hf).dist hd R.hd).loc R.hy
    refine ⟨_,(hl.par R.hx).weaken (l:=5) (by decide),?_⟩
    intro t
    have ht := hor t
    have hv := hin t
    have hu := heq t
    have h₁ : x t ≠ y t := by simp only [ne_eq,Fin.ext_iff];omega
    have h₂ : d t ≠ f t := by dsimp [d,f,distLabel];omega
    change link true a c {parent (x t),pos (y t),diff (d t),diff (f t)} ∧
      (∀ i ∈ ({parent (x t),pos (y t),diff (d t),diff (f t)} : Finset (Slot N)), Safe i) ∧
      Coherent hn {parent (x t),pos (y t),diff (d t),diff (f t)}
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · simp [h₂]
    · simp [bag,point,h₂]
      have hh := middle_switch (x t) a c (y t) hu.symm
      rw [dist_symm (x t) a] at hh
      convert hh using 1
      dsimp [d,f]
      ac_rfl
    · simp [Safe,d,f,distLabel];omega
    simp [Coherent,draw,tint,h₁,Ne.symm h₁]

end RandomTree.Reserve
