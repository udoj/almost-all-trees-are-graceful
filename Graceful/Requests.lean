import Graceful.ListRisk

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

variable {S : Finset ℕ} {F : ℕ → Slots m} {c : ℕ}

def uses (S : Finset ℕ) (F : ℕ → Slots m) (u : Index m) :=
  S.filter fun z => u ∈ (F z).image (atSlot m)

def thin (S : Finset ℕ) (F : ℕ → Slots m) (c : ℕ) :=
  (∀ z ∈ S, (F z).card ≤ c) ∧ ∀ u, (uses S F u).card ≤ c

theorem thin_empty (S : Finset ℕ) : thin (m:=m) S (fun _ => ∅) 0 := by simp [thin,uses]

theorem thin.insert (h : thin S F c) {f : ℕ → Slot (m+1)}
    (hi : Set.InjOn (fun t => atSlot m (f t)) (↑S)) :
    thin S (fun t => insert (f t) (F t)) (c+1) := by
  refine ⟨fun t ht => (card_insert_le _ _).trans (Nat.add_le_add_right (h.1 t ht) _),?_⟩
  intro u
  let T := S.filter fun t => atSlot m (f t) = u
  have ht : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi' j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hi'
    obtain ⟨h3,h4⟩ := mem_filter.mp hj
    exact hi h1 h3 (h2.trans h4.symm)
  refine le_trans (card_le_card (t:=uses S F u ∪ T) ?_)
    ((card_union_le _ _).trans (Nat.add_le_add (h.2 u) ht))
  intro i hi'
  obtain ⟨h1,h2⟩ := mem_filter.mp hi'
  rw [image_insert,mem_insert] at h2
  exact mem_union.mpr (h2.elim (fun h => .inr (mem_filter.mpr ⟨h1,h.symm⟩))
    (fun h => .inl (mem_filter.mpr ⟨h1,h⟩)))

def validAt (K L : ℕ) (i : Slot (m+1)) :=
  inRange i ∧ live K (atSlot m i) ∧ Placement.depth (atSlot m i) ≤ L

structure Requests (K L r : ℕ) (S : Finset ℕ) (F : ℕ → Slots m) : Prop where
  lo : K ≤ L
  hi : r ≤ 4
  few : thin S F r
  valid : ∀ t ∈ S, ∀ i ∈ F t, validAt K L i
  agree : ∀ t ∈ S, Reserve.Coherent (Nat.succ_pos m) (F t)

def check (S : Finset ℕ) (F : ℕ → Slots m) : Test (Index m) Hue (↥S) where
  slots t := (F t).image (atSlot m)
  want t := Reserve.shade (Nat.succ_pos m) (F t)
  weight _ := 1

def kept (S : Finset ℕ) (F : ℕ → Slots m) (U : Slots m) := S.filter fun i => F i ⊆ U

variable (a : Requests K L r S F)
include a

theorem Requests.bound (u : Index m) : exposure (check S F) u ≤ 4 := by
  have hc : (univ.filter fun i : ↥S => u ∈ (F i).image (atSlot m)).card ≤ 4 := by
    refine le_trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
      ((a.few.2 u).trans a.hi)
    exact fun i hi => mem_filter.mpr ⟨i.property,(mem_filter.mp hi).2⟩
  simp only [exposure,check,abs_one,sum_boole]
  exact_mod_cast hc

theorem Requests.zero {u : Index m} (h : ¬ (live K u ∧ Placement.depth u ≤ L)) :
    exposure (check S F) u = 0 := by
  apply sum_eq_zero
  intro i _
  apply if_neg
  intro hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact h (a.valid i i.property j hj).2

theorem Requests.forecast (b : Size m K q ξ p) :
    q^r*S.card ≤ Colour.forecast (fun _ => p) (check S F) := by
  have hp := b.positive
  have ht : q^r*S.card = ∑ _i : ↥S, q^r := by simp [mul_comm]
  rw [ht]
  apply sum_le_sum
  intro i _
  simp only [check,one_mul]
  have hh := card_image_le (s:=F i) (f:=atSlot m)
  apply le_trans (pow_le_pow_of_le_one hp.le b.qle (hh.trans (a.few.1 _ i.property)))
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => hp.le) fun _ _ => b.mass _

theorem Requests.survivors {y : Index m → Hue} (h : encodes (Nat.succ_pos m) U y) :
    Colour.score (check S F) y ≤ (kept S F U).card := by
  let W := univ.filter fun t : ↥S => ∀ i ∈ (F t).image (atSlot m),
    y i = Reserve.shade (Nat.succ_pos m) (F t) i
  have hw : W.card ≤ (kept S F U).card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro i hi
    refine mem_filter.mpr ⟨i.property,fun j hj => (h j).mpr ⟨(a.valid i i.property j hj).1,?_⟩⟩
    exact ((mem_filter.mp hi).2 _ (mem_image_of_mem _ hj)).trans
      (Reserve.shade_eq (a.agree i i.property) hj)
  simp only [Colour.score,check,one_mul,Colour.hit,sum_boole]
  exact_mod_cast hw

end RandomTree.Supply
