import Graceful.SplitCatalogue

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

open Prune Rounding Restricted
namespace Split
variable {k s b t d n j : ℕ} {G : SimpleGraph (Fin (m+1))} {z : Fin (m+1)}
    {Λ : Layout G z k r s b K t} {W : FixedPart Λ n}
    {E J : Type} [Fintype E] [Fintype J] {C : Catalogue Λ E}
    {w : E → ℝ} {N B δ u : ℝ}

variable {a : ℕ}

theorem Aggregate.model (h : Aggregate C p w j N a B q δ)
    (hm : 20 ≤ m) (hj : 20*j ≤ m) :
    Model (copies C hm hj).use (copies C hm hj).want (splitW p w) (palette p) N a B q δ := by
  have hc := cap_pos h.positive h.least
  refine ⟨h.scale,h.size,h.rank_pos,h.pair_nn,h.margin,h.positive,h.small,
    fun e => ⟨_,C.ticket e.1⟩,fun e => h.rank e.1,
    fun e => mul_nonneg (h.nn e.1) (part_pos hc e.2),?_,?_,?_⟩
  · intro i l hil
    exact (pairs hc w C.use i l).trans_le (h.pair i l hil)
  · intro e i hi
    rcases i with i|i
    · change q ≤ fixed.mass (C.want e.1 (.inl i))
      rw [h.tickets _ _ hi]
      simpa [fixed] using h.small
    exact h.least _
  intro i c
  change request (fun a : E × Tag => C.use a.1) (want C j) (splitW p w) i c ≤ _
  rcases i with i|⟨b,i⟩
  · rw [same_request hc C j w _ c (fun _ => rfl)]
    exact h.tokens i c
  cases b
  · rw [same_request hc C j w _ c (fun _ => rfl)]
    exact h.labels i c
  rw [diff_request]
  have hs : 0 ≤ share p m j i.val c := by
    unfold share
    apply sum_nonneg
    intro e _
    split
    · exact part_pos hc e
    exact le_rfl
  refine (mul_le_mul_of_nonneg_right (h.diffs i) hs).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (share_cost hc _ _ _ _) (sub_nonneg.mpr h.margin_le)

structure Plan (C : Catalogue Λ E) (p : Law Hue) (q : ℝ) (d j : ℕ) (J : Type) [Fintype J] where
  w : E → ℝ
  test : J → E → ℝ
  size : J
  order : ∀ e, test size e = ((C.X e).A.card:ℝ)
  scale : ℝ
  width : ℕ
  pair : ℝ
  error : ℝ
  bound : ℝ
  pos : 0 < bound
  aggregate : Aggregate C p w j scale width pair q error
  range : ∀ i e, test i e ∈ Set.Icc (0:ℝ) bound
  threshold : Rounding.threshold (Fintype.card J) width (enlarged q width pair bound)
    bound error ≤ scale
  cover : (Λ.forest.A.card:ℝ) + 2*error*scale ≤ (∑ e, w e*test size e) + (((m+1)/d:ℕ):ℝ)

def Plan.first (P : Plan C p q d j J) (hm : 20 ≤ m) (hj : 20*j ≤ m) :
    First (copies C hm hj) p d J where
  w := splitW p P.w
  test i e := P.test i e.1
  size := P.size
  order e := P.order e.1
  scale := P.scale
  width := P.width
  pair := P.pair
  least := q
  error := P.error
  bound := P.bound
  pos := P.pos
  model := P.aggregate.model hm hj
  range i e := P.range i e.1
  threshold := P.threshold
  cover := by
    rw [preserved (cap_pos P.aggregate.positive P.aggregate.least)]
    exact P.cover

def Plan.lower (P : Plan C p q d j J) (f : E → ℝ) (v : ℝ) :=
  ∃ i, P.test i = f ∧ v + 2*P.error*P.scale ≤ ∑ e, P.w e*f e

theorem Plan.lift_lower (P : Plan C p q d j J) (hm : 20 ≤ m) (hj : 20*j ≤ m)
    {f : E → ℝ} {v : ℝ} (h : P.lower f v) :
    Lower (P.first hm hj) (fun e => f e.1) v := by
  obtain ⟨i,rfl,hi⟩ := h
  exact ⟨i,rfl,hi.trans_eq (preserved (cap_pos P.aggregate.positive P.aggregate.least)
    P.w (P.test i)).symm⟩

end Split

end RandomTree.Supply
