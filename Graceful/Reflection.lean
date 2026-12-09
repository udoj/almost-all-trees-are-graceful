import Graceful.Perfect

/-! The three involutions compare parents, middle positions and differences.
The paths in each comparison share their four other slots. -/
noncomputable section
namespace RandomTree.Placement
open Finset Function Slot Fractional
open scoped Classical
variable {N : ℕ} {U : Finset (Slot N)}

def focus (j : Fin 3) (z : Triple N) : Slot N :=
  if j = 0 then parent z.1 else if j = 1 then pos z.2.1 else diff (distLabel z.1 z.2.1)

def reflectPair (j : Fin 3) (z w : Triple N) : Prop :=
  if j = 0 then
    z.1.val + w.1.val = z.2.1.val + z.2.2.val ∧ w.2.1 = z.2.2 ∧ w.2.2 = z.2.1
  else if j = 1 then
    w.1 = z.1 ∧ w.2.2 = z.2.2 ∧ z.1.val + z.2.2.val = z.2.1.val + w.2.1.val
  else w = (z.1,z.2.2,z.2.1)

theorem reflect_symm {j : Fin 3} {z w : Triple N} (h : reflectPair j z w) :
    reflectPair j w z := by
  rcases z with ⟨a,x,y⟩
  rcases w with ⟨b,u,v⟩
  unfold reflectPair at *
  split_ifs at * <;> simp only [Prod.mk.injEq] at * <;> omega

theorem reflect_unique {j : Fin 3} {z w w' : Triple N} (h : reflectPair j z w)
    (h' : reflectPair j z w') : w = w' := by
  rcases z with ⟨a,x,y⟩
  rcases w with ⟨b,u,v⟩
  rcases w' with ⟨c,r,s⟩
  unfold reflectPair at *
  split_ifs at * <;> simp only [Prod.mk.injEq] at * <;> omega

theorem reflect_bag {j : Fin 3} {z w : Triple N} (h : reflectPair j z w) :
    pathBag z.1 z.2.1 z.2.2 + unitSlot (focus j w) =
    pathBag w.1 w.2.1 w.2.2 + unitSlot (focus j z) := by
  rcases z with ⟨a,x,y⟩
  rcases w with ⟨b,u,v⟩
  simp only [reflectPair] at h
  simp only [pathBag,focus]
  split_ifs at *
  · obtain ⟨hh,hu,hv⟩ := h
    subst u v
    have hd : distLabel b y = distLabel a x := by unfold distLabel;omega
    rw [hd,dist_symm y x]
    ac_rfl
  · obtain ⟨hb,hv,hh⟩ := h
    subst b v
    have hd : distLabel a u = distLabel x y := by unfold distLabel;omega
    have he : distLabel u y = distLabel a x := by unfold distLabel;omega
    rw [hd,he]
    ac_rfl
  simp only [Prod.mk.injEq] at h
  obtain ⟨hb,hu,hv⟩ := h
  subst b u v
  rw [dist_symm y x]
  ac_rfl

theorem incidence_bag (z : ↥(paths U)) (l : ↥U) :
    incidence U z l = (pathBag z.val.1 z.val.2.1 z.val.2.2 l.val:ℝ) := by
  rw [← path_bag_eq z,bag_apply]
  simp [incidence,matrix,Rounding.inc,block,within]

theorem reflect_incidence {j : Fin 3} {z w : ↥(paths U)} {i t : ↥U}
    (h : reflectPair j z.val w.val) (hu : focus j z.val = i.val)
    (ht : focus j w.val = t.val) (l : ↥U) :
    incidence U z l - incidence U w l = basis i l - basis t l := by
  have hh := congrArg (fun b : Bag N => (b l.val:ℝ)) (reflect_bag h)
  rw [ht,hu] at hh
  have hf (s : ↥U) : (unitSlot s.val l.val:ℝ) = basis s l := by
    simp [unitSlot,basis,Subtype.val_inj]
  simp only [Pi.add_apply,Nat.cast_add,hf] at hh
  rw [incidence_bag,incidence_bag]
  linarith only [hh]

end RandomTree.Placement
