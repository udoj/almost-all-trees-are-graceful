import Graceful.LevelWindows

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
abbrev orderR (m : ℕ) : ℝ := ((m+1:ℕ):ℝ)
abbrev widthR (t : ℕ) := 2*(t+9)
def waste (m t D : ℕ) (ε : ℝ) := need m (widthR t) (3/D) ε + ε*orderR m + 400*D

variable {D h M : ℕ} {β η ε : ℝ} {A : Finset ℕ}

theorem window_size (m j l : ℕ) : (window m j l).card ≤ l+1 := by
  have hs : window m j l ⊆ Icc (m-l) m := by
    intro i hi
    obtain ⟨hv,hh⟩ := mem_filter.mp hi
    rw [mem_Icc] at hv ⊢;omega
  exact (card_le_card hs).trans (by rw [Nat.card_Icc];omega)

theorem range_size (m : ℕ) {S : Finset ℕ} (h : S ⊆ Icc 1 m) : (S.card:ℝ) ≤ orderR m := by
  apply Nat.cast_le.mpr
  exact (card_le_card h).trans (by rw [Nat.card_Icc];omega)

theorem draw_cost (he : 0 ≤ ε) {c : ℝ} (hc : c ≤ 1) (h : A ⊆ Icc 1 m) :
    c*A.card - ε*orderR m - 400*D ≤ (1-ε)*(c*A.card-400*D) := by
  have hh := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (Nat.cast_nonneg A.card) hc).trans
    (range_size m h)) he
  linarith only [hh,show 0 ≤ ε*D by positivity]

variable {G : SimpleGraph (V m)} {z : V m} {Λ : Layout G z k r s b K t}
    {W : FixedPart Λ n}

structure Operating (W : FixedPart Λ n) (J : Levels m D (4+28*n) j M) (p : Law Hue)
    (β η ε : ℝ) : Prop where
  width : Width D
  good : ∀ i, Fits Λ n D (J.T i) p β η
  eps : 0 ≤ ε
  small : ε ≤ 1
  many : 1 ≤ β*M
  loss : 0 ≤ η

namespace Pieces
variable (U : Pieces W) (J : Levels m D (4+28*n) j M) (ht : G.IsTree)
    (h : Operating W J p β η ε)

theorem mix_loads :
    let B := U.blend p J ht h.width ε h.small
    (∀ v, B.tickets v ≤ 1-ε) ∧
    (∀ v c, B.atLabel v c ≤ (1-ε)*p.mass c) ∧
    ∀ v : V m, B.atDiff v.val ≤ (1-ε)*Split.capacity p m j v.val := by
  let B := U.blend p J ht h.width ε h.small
  have hn := sub_nonneg.mpr h.small
  have hs (i : Fin M) : J.T i ≤ Fintype.card (Aux W) := by rw [aux_card];exact (h.good i).stars
  refine ⟨fun v => ?_,fun v c => ?_,fun v => ?_⟩
  · have hh : B.tickets v = U.mixture p J ε (askToken v) :=
      U.mixture_eq p J ht h.width h.small (askToken v)
    change B.tickets v ≤ _
    rw [hh,mixture]
    exact mul_le_of_le_one_right hn (freq_le J.num fun i => U.level_token p (J.geom i) (hs i) v)
  · have hh : B.atLabel v c = U.mixture p J ε (askPos Λ.sites.parents v c) :=
      U.mixture_eq p J ht h.width h.small (askPos Λ.sites.parents v c)
    change B.atLabel v c ≤ _
    rw [hh,mixture]
    exact mul_le_mul_of_nonneg_left (J.average h.many (fun i =>
      U.level_pos (J.geom i) (h.good i) v c)) hn
  have hh : B.atDiff v.val = U.mixture p J ε (askDiff G v.val) :=
    U.mixture_eq p J ht h.width h.small (askDiff G v.val)
  change B.atDiff v.val ≤ _
  rw [hh,mixture]
  exact mul_le_mul_of_nonneg_left (freq_le J.num fun i =>
    U.level_diffs (J.geom i) (h.good i) (by omega)) hn

theorem mix_counts :
    let B := U.blend p J ht h.width ε h.small
    (Λ.forest.A.card:ℝ)-ε*orderR m ≤ B.vertices ∧
    ((Λ.forest.A ∩ Λ.sites.parents).card:ℝ)-ε*orderR m ≤ B.parents ∧
    ((internal G Λ.forest.A).card:ℝ)-ε*orderR m ≤ B.edges := by
  let B := U.blend p J ht h.width ε h.small
  have h₁ : (Λ.forest.A.card:ℝ) ≤ orderR m := Nat.cast_le.mpr (by simpa using card_le_univ Λ.forest.A)
  have h₂ := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (inter_subset_left
    (s₁:=Λ.forest.A) (s₂:=Λ.sites.parents)))).trans h₁
  have h₃ := (Nat.cast_le (α:=ℝ) |>.mpr ((forest_edges ht Λ.forest.A).trans (Nat.sub_le _ _))).trans h₁
  have low (f : Finset (V m) → ℕ) {x : ℝ} (hx : x ≤ orderR m)
      (hh : ∀ i, x ≤ U.level p (J.geom i) (askSize f)) :
      x - ε*orderR m ≤ ∑ e, B.weight e * (f (B.part e):ℝ) := by
    refine le_trans ?_ (le_of_eq (U.mixture_eq p J ht h.width h.small (askSize f)).symm)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_freq J.num hh) (sub_nonneg.mpr h.small))
    linarith only [mul_le_mul_of_nonneg_left hx h.eps]
  exact ⟨low Finset.card h₁ (fun i => (U.level_counts p (J.geom i)).1),
    low (fun A => (A ∩ Λ.sites.parents).card) h₂ (fun i => (U.level_counts p (J.geom i)).2.1),
    low (fun A => (internal G A).card) h₃ (fun i => (U.level_counts p (J.geom i)).2.2)⟩

theorem taken (c : ℝ) (hc : c ≤ 1)
    (ha : ∀ d ∈ A, d ≤ m ∧ 0 < d ∧ 4+28*n ≤ m-d ∧ c ≤ if m-d < j then 1 else Split.cap p-η) :
    let B := U.blend p J ht h.width ε h.small
    c*A.card-ε*orderR m-400*D ≤ ∑ d ∈ A, B.atDiff d := by
  have hs : A ⊆ Icc 1 m := fun d hd => mem_Icc.mpr ⟨(ha d hd).2.1,(ha d hd).1⟩
  refine (draw_cost h.eps hc hs).trans ((U.mix_interval J h.good h.loss h.small A c hc ha).trans_eq ?_)
  exact sum_congr rfl fun d _ => (U.mixture_eq p J ht h.width h.small (askDiff G d)).symm

end Pieces

end RandomTree.Supply.Box
