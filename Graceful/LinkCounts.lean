import Graceful.PoolSupply
import Graceful.PositionLinks

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

def count (m : ℕ) (q : ℝ) := ⌈density5 q*m⌉₊

def links (U : Slots m) (k : ℕ) (u v : Slot (m+1)) :=
  ∀ i s : ↥U, i.val = u → s.val = v → k ≤ (options (regular U) i s).card

theorem links.reverse {u v : Slot (m+1)} {k : ℕ} (hl : links U k u v) (hs : part u = part v) :
    links U k v u := by
  intro i s hi ht
  refine (hl s i ht hi).trans ?_
  apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
  rintro ⟨x,y⟩ h
  obtain ⟨hr,h1,h2,ho1,ho2⟩ := (mem_filter.mp h).2
  have he : side U i = side U s := by simp [side,hi,ht,hs]
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  unfold compares
  rw [he]
  exact ⟨reflect_symm hr,h2,h1,ho2,ho1⟩

theorem count_links {u v : Slot (m+1)} {S : Finset ℕ} {k : ℕ} (hs : k ≤ S.card)
    (f : Triple (m+1) → ℕ)
    (h : u ∈ U → v ∈ U → ∀ t ∈ S, ∃ e e' : PathIn U,
      reflectPair (part u) e.val e'.val ∧ focus (part u) e.val = u ∧
      focus (part u) e'.val = v ∧ short e.val ∧ short e'.val ∧ f e.val = t) :
    links U k u v := by
  intro i s hi hj
  refine hs.trans (le_trans (card_le_card (t:=(options (regular U) i s).image
    (fun z => f z.1.val)) ?_) card_image_le)
  intro t ht
  obtain ⟨e,e',hr,h1,h2,ho,ho',he⟩ := h (hi ▸ i.property) (hj ▸ s.property) t ht
  refine mem_image.mpr ⟨(e,e'),mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩
  simp only [compares,side,hi,hj]
  exact ⟨hr,h1,h2,ordinary_path ho,ordinary_path ho'⟩

theorem Size.enough {S : Finset ℕ} {F : ℕ → Slots m} (a : Size m K q ξ p)
    (h : Requests K m r S F) (hs : m ≤ 200*S.card) :
    Risk (m:=m) p K q ξ 1 (fun U => count m q + 8 ≤ (kept S F U).card) := by
  refine (h.reliable a).weaken ?_
  intro V hv
  have hx := a.positive
  have hc := Nat.ceil_lt_add_one (show 0 ≤ density5 q*m by unfold density5; positivity)
  have hh : (m:ℝ) ≤ 200*S.card := by exact_mod_cast hs
  have ht := pow_le_pow_of_le_one hx.le a.qle h.hi
  have hb := pow_le_pow_of_le_one hx.le a.qle (by decide : 4 ≤ 5)
  have hq : 0 ≤ q^4 := by positivity
  unfold count
  have he : (⌈density5 q*m⌉₊:ℝ)+8 ≤ (kept S F V).card := by
    unfold density5 at hc ⊢
    linarith only [hc,a.large,hv,mul_le_mul_of_nonneg_left hh hq,
      mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) S.card),
      mul_le_mul_of_nonneg_right hb a.mpos.le]
  exact_mod_cast he

theorem choose_many {A : Type} [Fintype A] (V : Finset A) {S : Finset ℕ} (f : A → ℕ)
    (h : ∀ t ∈ S, ∃ a ∈ V, f a = t) : S.card ≤ V.card :=
  (card_le_card (show S ⊆ V.image f from fun i hi => mem_image.mpr (h i hi))).trans card_image_le

end RandomTree.Supply
