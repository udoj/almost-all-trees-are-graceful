import Graceful.SplitMass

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

def want (C : Catalogue Λ E) (j : ℕ) (a : E × Tag) : Resource (m+1) → Hue
  | .inr (true,i) => paintDiff m j i.val a.2
  | v => C.want a.1 v

theorem avoids (a : Tag) {i : ℕ} (hi : i ≤ m-j) : paintDiff m j i a ≠ 1 := by
  simp only [paintDiff,if_pos hi,side]
  split <;> decide

def copies (C : Catalogue Λ E) (hm : 20 ≤ m) (hj : 20*j ≤ m) :
    Catalogue Λ (E × Tag) where
  X a := C.X a.1
  use a := C.use a.1
  want := want C j
  token a := C.token a.1
  ticket a := C.ticket a.1
  inside a := C.inside a.1
  region a := C.region a.1
  separated a b := C.separated a.1 b.1
  positions a := C.positions a.1
  lengths a i hi := by
    obtain ⟨v,hv,hu,_⟩ := C.lengths a.1 i hi
    exact ⟨v,hv,hu,fun h => avoids _ (by omega)⟩

omit [Fintype E] in
theorem copies_avoid (C : Catalogue Λ E) (hm : 20 ≤ m) (hj : 20*j ≤ m)
    (a : E × Tag) (i : ℕ) (hi : i ≤ m-j) :
    (copies C hm hj).want a (.inr (true,lab m i)) ≠ 1 := by
  apply avoids
  rw [lab_val (by omega : i ≤ m)]
  exact hi

theorem same_request (hp : 0 < cap p) (C : Catalogue Λ E) (j : ℕ) (w : E → ℝ)
    (i : Resource (m+1)) (c : Hue) (hh : ∀ a, want C j a i = C.want a.1 i) :
    request (fun a : E × Tag => C.use a.1) (want C j) (splitW p w) i c =
    request C.use C.want w i c := by
  unfold request
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  simp only [hh,splitW]
  by_cases hu : i ∈ C.use e ∧ C.want e i = c
  · simp only [if_pos hu,← mul_sum,sum_weights hp,mul_one]
  simp only [if_neg hu,sum_const_zero]

theorem diff_request (p : Law Hue) (C : Catalogue Λ E) (j : ℕ) (w : E → ℝ)
    (i : Label m) (c : Hue) :
    request (fun a : E × Tag => C.use a.1) (want C j) (splitW p w) (.inr (true,i)) c =
      Rounding.load C.use w (.inr (true,i)) * share p m j i.val c := by
  unfold request Rounding.load
  rw [Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro e _
  by_cases hu : Sum.inr (true,i) ∈ C.use e
  · simp only [inc,hu,if_true,true_and,mul_one,want,share,splitW,mul_sum]
    apply sum_congr rfl
    intro a _
    split <;> simp
  simp [inc,hu]

def capacity (p : Law Hue) (m j i : ℕ) := if i ≤ m-j then cap p else 1

theorem share_cost (hc : 0 < cap p) (m j i : ℕ) (c : Hue) :
    capacity p m j i * share p m j i c ≤ p.mass c := by
  unfold capacity
  split
  next h => exact share_low p hc h c
  next h => rw [share_high p hc (lt_of_not_ge h),one_mul]

/-- The aggregate demand at a difference is compared directly with its
probability of being available. -/
structure Aggregate (C : Catalogue Λ E) (p : Law Hue) (w : E → ℝ) (j : ℕ)
    (N : ℝ) (k : ℕ) (B q δ : ℝ) : Prop where
  scale : 1 ≤ N
  size : (Fintype.card (Resource (m+1)):ℝ) ≤ N
  rank_pos : 1 ≤ k
  pair_nn : 0 ≤ B
  margin : 0 < δ
  margin_le : δ ≤ 1
  positive : 0 < q
  small : q ≤ 1
  least : ∀ c, q ≤ p.mass c
  rank : ∀ e, (C.use e).card ≤ k
  nn : ∀ e, 0 ≤ w e
  pair : ∀ i l, i ≠ l → link C.use w i l ≤ B/N
  tickets : ∀ e i, Sum.inl i ∈ C.use e → C.want e (.inl i) = 0
  tokens : ∀ i c, request C.use C.want w (.inl i) c ≤ (1-δ)*fixed.mass c
  labels : ∀ i c, request C.use C.want w (.inr (false,i)) c ≤ (1-δ)*p.mass c
  diffs : ∀ i, Rounding.load C.use w (.inr (true,i)) ≤ (1-δ)*capacity p m j i.val

end Split

end RandomTree.Supply
