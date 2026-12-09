import Graceful.ForestProfile

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
open Prune.Periodic
variable {D T H h R M i : ℕ}
variable {P side : Bool} {x : V m}


def residue (side : Bool) := (Pendant.Table.free side).toFinset

theorem residue_mem {x : ℕ} : x ∈ residue side ↔ x ∈ Pendant.Table.free side :=
  List.mem_toFinset

def sparseSlots (R : ℕ) (P side : Bool) :=
  ((range R) ×ˢ residue side).image fun x => pad P side + (21*x.1+x.2)

theorem sparse_size (R) (P side) : (sparseSlots R P side).card = R*7 := by
  obtain ⟨h₁,h₂,h₃⟩ := Pendant.Table.free_bounds side
  unfold sparseSlots
  rw [card_image_of_injOn,card_product,card_range,residue,List.toFinset_card_of_nodup h₂,h₁]
  rintro ⟨a,b⟩ hx ⟨c,d⟩ hy he
  have h₄ := h₃ b (residue_mem.mp (mem_product.mp hx).2)
  have h₅ := h₃ d (residue_mem.mp (mem_product.mp hy).2)
  dsimp only at he
  exact Prod.ext (show a = c by omega) (show b = d by omega)

def centers (D : ℕ) (P side : Bool) (low : Prop) :=
  if low then sparseSlots (D/21) P side else Ico (pad P side) (pad P side+D)

structure Width (D : ℕ) : Prop where
  big : 100 ≤ D
  full : D % 21 = 0

theorem Width.pos (h : Width D) : 0 < D := by have := h.big;omega

theorem Width.count (h : Width D) (P side : Bool) (low : Prop) :
    (centers D P side low).card = if low then D/3 else D := by
  have := h.full
  unfold centers
  split <;> simp [sparse_size];omega

theorem Width.enough (h : Width D) (P side : Bool) (low : Prop) :
    D ≤ 3*(centers D P side low).card ∧ (¬low → (centers D P side low).card = D) := by
  rw [h.count]
  have := h.full
  split <;> constructor <;> first | omega | tauto

theorem Width.nonempty (h : Width D) (P side : Bool) (low : Prop) :
    (centers D P side low).Nonempty := by
  have := (h.enough P side low).1
  have := h.big
  rw [← card_pos];omega

theorem center_slot {low : Prop} {a : ℕ} (ha : a ∈ centers D P side low) :
    pad P side ≤ a ∧ a < pad P side+D ∧
      (low → (a-pad P side)%21 ∈ Pendant.Table.free side) := by
  unfold centers at ha
  split at ha
  · obtain ⟨⟨u,v⟩,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨hu,hv⟩ := mem_product.mp hv
    rw [mem_range] at hu
    have hf := residue_mem.mp hv
    have := (Pendant.Table.free_bounds _).2.2 _ hf
    dsimp only
    refine ⟨by omega,by omega,fun _ => ?_⟩
    rwa [show (pad P side + (21*u+v)-pad P side)%21=v by omega]
  next hn =>
    exact ⟨(mem_Ico.mp ha).1,(mem_Ico.mp ha).2,fun h => (hn h).elim⟩

def grid (D h j T : ℕ) := (range (T/D)).filter fun i =>
  h+20*D ≤ 4*(D*i) ∧ 4*(D*i)+16*D ≤ T ∧
    (4*(D*i)+16*D ≤ j ∨ j ≤ 4*(D*i)) ∧ (4*(D*i)+16*D ≤ 3*h ∨ 3*h+16*D ≤ 4*(D*i))

theorem grid_mem (hD : Width D) :
    i ∈ grid D h j T ↔ h+20*D ≤ 4*(D*i) ∧ 4*(D*i)+16*D ≤ T ∧
    (4*(D*i)+16*D ≤ j ∨ j ≤ 4*(D*i)) ∧ (4*(D*i)+16*D ≤ 3*h ∨ 3*h+16*D ≤ 4*(D*i)) := by
  rw [grid,mem_filter,mem_range,← Nat.succ_le_iff,Nat.le_div_iff_mul_le hD.pos,
    Nat.mul_comm _ D,Nat.mul_succ]
  omega

def centerLaw (m D h i : ℕ) (hD : Width D) (P side : Bool) :=
  uniformOff m side (D*i) (centers D P side (4*(D*i) < 3*h)) (hD.nonempty _ _ _)
def leafLaw (m D i : ℕ) (hD : Width D) (side : Bool) :=
  uniformOff m (!side) (3*D*i) (range (4*(3*D)))
    (nonempty_range_iff.mpr (by have := hD.pos;omega))

theorem center_bounds {hD : Width D} (hi : i ∈ grid D h j T) (hT : 10*T ≤ m)
    (hx : (centerLaw m D h i hD P side).mass x ≠ 0) :
    D*i+pad P side ≤ offsetAt side x ∧ offsetAt side x < D*i+pad P side+D ∧
    (4*(D*i) < 3*h → (offsetAt side x - pad P side)%21 ∈ Pendant.Table.free side) ∧
    4*offsetAt side x ≤ T := by
  obtain ⟨a,ha,rfl⟩ := support hx
  obtain ⟨hl,hr,hf⟩ := center_slot ha
  have := (grid_mem hD).mp hi
  have hh := pad_le P side
  have hb := hD.big
  rw [offset_place _ (by omega)]
  refine ⟨by omega,by omega,fun hu => ?_,by omega⟩
  have hv := Nat.dvd_mul_right 21 ((D/21)*i)
  have he : 21*(D/21)*i = D*i := by rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hD.full)]
  rw [← Nat.mul_assoc,he] at hv
  have he' := Nat.mod_eq_zero_of_dvd hv
  rw [show (D*i+a-pad P side)%21 = (a-pad P side)%21 by omega]
  exact hf hu

theorem leaf_bounds {hD : Width D} (hi : i ∈ grid D h j T) (hT : 10*T ≤ m)
    (hx : (leafLaw m D i hD side).mass x ≠ 0) :
    3*(D*i) ≤ offsetAt (!side) x ∧ offsetAt (!side) x < 3*(D*i)+12*D ∧
    3*h+100 < 4*offsetAt (!side) x ∧ offsetAt (!side) x < T := by
  obtain ⟨a,ha,rfl⟩ := support hx
  rw [mem_range] at ha
  have := (grid_mem hD).mp hi
  have hb := hD.big
  rw [mul_assoc 3 D i,offset_place _ (by omega)]
  omega

end RandomTree.Supply.Box
