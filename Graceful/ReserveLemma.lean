import Graceful.GoodDraw

/-! A finite reserve theorem after edits. The inputs are counts and
inequalities. No path packing or preassigned switch is an input. -/
noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Slot Colour
open scoped Classical
variable {N : ℕ} {S R Q A : Finset (Slot N)} {p : Law Hue} {q β a δ : ℝ} {y : Draw N → Hue}

theorem measured.total (h : measured A Q R a δ) :
    (R.card:ℝ) + Q.card ≤ 4*a*A.card + 6*δ := by
  have ht (B : Finset (Slot N)) :
      (profile B 0:ℝ) + profile B 1 + profile B 2 = B.card := by exact_mod_cast group_profile B
  rw [← ht R,← ht Q,← ht A]
  linarith only [(abs_lt.mp (h 0).1).2,(abs_lt.mp (h 1).1).2,(abs_lt.mp (h 2).1).2,
    (abs_lt.mp (h 0).2).2,(abs_lt.mp (h 1).2).2,(abs_lt.mp (h 2).2).2]

structure Setup (S : Finset (Slot N)) (p : Law Hue) (y : Draw N → Hue) (q β : ℝ) where
  D : Finset (Slot N)
  M : ℕ
  l : ℕ
  a : ℝ
  δ : ℝ
  ε : ℝ
  j : ℕ
  watch : Fin j → Finset (Slot N)
  edits : Edits S D y p q (β*N) M
  count : S.card ≤ N
  share : 0 < a
  limited : 4*a ≤ 1
  positive : 0 < δ
  groups : ∀ i, 3*δ + 4*l + 1 ≤ (profile (ordinarySlots S) i:ℝ)*a
  paths : 5*(l:ℝ) + δ ≤ (M:ℝ)*a^5
  room : 44*ε*N ≤ 5*l
  failure : (Fintype.card (Checks S (Fin j)):ℝ)*errorProb N δ < 1
  budget : (D.card:ℝ)+4805*(4*a*(ordinarySlots S).card+6*δ) ≤ (allowance q N:ℝ)
  small : 4805*(4*a*(ordinarySlots S).card+6*δ) < (S.card:ℝ)

namespace Setup
variable (u : Setup S p y q β)

def Thin (u : Setup S p y q β) (Q R : Finset (Slot N)) :=
  Q ⊆ ordinarySlots S ∧ R ⊆ ordinarySlots S ∧ Sizes R Q u.l ∧
  measured (ordinarySlots S) Q R u.a u.δ ∧ controlled u.watch (ordinarySlots S) Q R u.a u.δ

theorem choose (hN : 0 < N) (hy : Good p q β y) :
    ∃ Q R, u.Thin Q R ∧ Placement.Supply Q (S \ Q) u.l u.ε := by
  obtain ⟨Q,hq,R,hr,hs,hm,hc,hp⟩ := thinning hN u.count u.share u.limited u.positive
    (filter_subset eligible S) (fun _ h => (mem_filter.mp h).2) u.watch
    (u.edits.paths hN hy.1 hy.2.1 hy.2.2) u.groups u.paths u.room u.failure
  exact ⟨Q,R,⟨hq,hr,hs,hm,hc⟩,hp⟩

theorem Thin.limits {u : Setup S p y q β} (h : u.Thin Q R) :
    u.D.card + 4805*(R.card+Q.card) ≤ allowance q N ∧
    4805*(R.card+Q.card) < S.card := by
  have hv := mul_le_mul_of_nonneg_left h.2.2.2.1.total (by norm_num : (0:ℝ) ≤ 4805)
  have hb := (add_le_add_left hv (u.D.card:ℝ)).trans u.budget
  have hs := hv.trans_lt u.small
  exact ⟨by exact_mod_cast hb,by exact_mod_cast hs⟩

theorem Thin.sub {u : Setup S p y q β} (h : u.Thin Q R) : R ∪ Q ⊆ S :=
  (union_subset h.2.1 h.1).trans (filter_subset _ _)

end Setup
end RandomTree.Reserve
