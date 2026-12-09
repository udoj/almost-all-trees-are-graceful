import Graceful.WindowCounts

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

abbrev Tag := Hue × Bool

def side (b : Bool) : Hue := if b then 2 else 0
def cap (p : Law Hue) := p.mass 0 + p.mass 2
def fraction (p : Law Hue) (b : Bool) := p.mass (side b) / cap p
def partWeight (p : Law Hue) (a : Tag) := p.mass a.1 * fraction p a.2

theorem cap_eq (p : Law Hue) : cap p = 1 - p.mass 1 := by
  have hs := p.total
  simp [Hue,Fin.sum_univ_succ] at hs
  unfold cap
  linarith

theorem cap_pos (hq : 0 < q) (hp : ∀ i, q ≤ p.mass i) : 0 < cap p :=
  add_pos (hq.trans_le (hp 0)) (hq.trans_le (hp 2))

theorem fraction_sum (hp : 0 < cap p) : ∑ b, fraction p b = 1 := by
  rw [Fintype.sum_bool,fraction,fraction,← add_div,div_eq_iff hp.ne',one_mul]
  simp [side,cap,add_comm]

theorem sum_weights (hp : 0 < cap p) : ∑ a, partWeight p a = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [partWeight,← mul_sum,fraction_sum hp,mul_one,p.total]

theorem part_pos (hp : 0 < cap p) (a : Tag) : 0 ≤ partWeight p a :=
  mul_nonneg (p.pos _) (div_nonneg (p.pos _) hp.le)

def paintDiff (m j d : ℕ) (a : Tag) := if d ≤ m-j then side a.2 else a.1
def share (p : Law Hue) (m j d : ℕ) (c : Hue) :=
  ∑ a, if paintDiff m j d a = c then partWeight p a else 0

theorem share_high (p : Law Hue) (hp : 0 < cap p) {i : ℕ} (hi : m-j < i) (c : Hue) :
    share p m j i c = p.mass c := by
  unfold share
  rw [Fintype.sum_prod_type]
  simp only [paintDiff,if_neg (not_le.mpr hi),partWeight]
  rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,if_true,← mul_sum,fraction_sum hp,mul_one]

theorem share_low (p : Law Hue) (hp : 0 < cap p) {i : ℕ} (hi : i ≤ m-j) (c : Hue) :
    cap p * share p m j i c ≤ p.mass c := by
  have hh : share p m j i c = ∑ b, if side b = c then fraction p b else 0 := by
    unfold share
    rw [Fintype.sum_prod_type]
    simp only [paintDiff,if_pos hi,partWeight]
    calc
      _ = ∑ a, p.mass a * (∑ b, if side b = c then fraction p b else 0) := by
        apply sum_congr rfl
        intro a _
        rw [mul_sum]
        apply sum_congr rfl
        intro b _
        split <;> simp
      _ = _ := by rw [← sum_mul,p.total,one_mul]
  rw [hh,Fintype.sum_bool]
  fin_cases c
  · simp [side,fraction,mul_div_cancel₀ _ hp.ne']
  · simpa [side] using p.pos 1
  simp [side,fraction,mul_div_cancel₀ _ hp.ne']

def splitW (p : Law Hue) (w : E → ℝ) (e : E × Tag) := w e.1 * partWeight p e.2

theorem preserved (hp : 0 < cap p) (w f : E → ℝ) :
    ∑ a : E × Tag, splitW p w a*f a.1 = ∑ e, w e*f e := by
  rw [Fintype.sum_prod_type]
  simp only [splitW,← sum_mul,← mul_sum,sum_weights hp,mul_one]

theorem pairs (hp : 0 < cap p) (w : E → ℝ) {V : Type} [DecidableEq V]
    (s : E → Finset V) (i j : V) :
    link (fun a : E × Tag => s a.1) (splitW p w) i j = link s w i j := by
  simpa only [link,Rounding.load,inc,mul_assoc] using preserved hp w (fun e => inc s i e * inc s j e)

end Split

end RandomTree.Supply
