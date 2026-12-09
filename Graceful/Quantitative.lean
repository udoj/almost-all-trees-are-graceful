import Graceful.OneSlot
import Graceful.Cost

/-! Inputs to the numerical part of the fractional completion argument.
The lists are finite sets of paths and comparisons on the edited sets.
No fractional matching, correction, or rounding is supplied. -/
noncomputable section
namespace RandomTree.Placement
open Finset Function Slot Fractional Colour
open scoped Classical
variable {N r : ℕ} {U : Finset (Slot N)} {η m β ε ξ B : ℝ}
  {x : Draw N → Hue} {w : Triple N → ℝ} {p : Law Hue}

structure Counts (p : Law Hue) (w : Triple N → ℝ) (x : Draw N → Hue)
    (η : ℝ) (U : Finset (Slot N)) (m β ε ξ B : ℝ) where
  hn : 0 < N
  edges : (N:ℝ) ≤ 2*m
  slots : (Fintype.card ↥U:ℝ) ≤ 3*m
  hb : 0 < β
  small : β ≤ 1
  he : 0 < ε
  ratio : ε ≤ β^4/10^9
  hξ : 0 < ξ
  hB : 0 ≤ B
  y : Draw N → Hue
  D : Finset (Draw N)
  paint : encodes hn U y
  agree : ∀ j ∉ D, x j = y j
  d : ℝ
  hd : 0 ≤ d
  error : 5*(η+d) ≤ 2*ε^2
  edits : ∀ i : ↥U, ∀ r, ∑ j ∈ D, exposure (trials w (r,draw hn i.val)) j ≤ d
  O : Finset ↥U
  P : Pools O
  amount : β*ξ*m^2 ≤ P.μ
  ordinary_count : 5*β*m^2 ≤ P.ν
  overlap : P.R ≤ 4/β
  T : Fin 3 → Finset ↥U
  c : ℕ
  k : ℕ
  g : ℕ
  hc : β*m ≤ c
  hk : β*m ≤ k
  hg : β*m ≤ g
  centres : ∀ j, (T j).card = c
  comparisons : ∀ i ∈ O, ∀ t ∈ T (side U i), g ≤ (common O k i t).card
  F : Finset (PathIn U)
  size : β*m^3 ≤ (F.card:ℝ)
  inside : ∀ e ∈ F, ordinary O e
  nn : ∀ e, 0 ≤ w e
  upper : ∀ i : ↥U, nominalLoad p w i.val ≤ 1 - 50*ε^2
  total : ∑ i : ↥U, (1 - nominalLoad p w i.val) ≤ 900*ε^2*m
  rare : ∀ i ∉ O, 1 - nominalLoad p w i.val ≤ 250*ε^2
  uniform : ∀ e, ordinary O e → ε/(32*m^2) ≤ w e.val
  bound : ∀ e, w e ≤ B/m^2

def Counts.design (a : Counts p w x η U m β ε ξ B) (r : ℕ) :
    Design p w x η U r (8*(B+5/(β*ξ))) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast a.hn
  have hm : 0 < m := by linarith only [hn,a.edges]
  have hb := a.hb
  have he := a.he
  have hpos : 0 < β*m := by positivity
  have hf : 0 < (a.F.card:ℝ) := lt_of_lt_of_le (by positivity) a.size
  refine {
    hn := a.hn, y := a.y, D := a.D, paint := a.paint, agree := a.agree
    d := a.d, hd := a.hd, local_edits := a.edits, O := a.O, P := a.P
    T := a.T, c := a.c, k := a.k, g := a.g
    hc := by exact_mod_cast hpos.trans_le a.hc
    hk := by exact_mod_cast hpos.trans_le a.hk
    hg := by exact_mod_cast hpos.trans_le a.hg
    centres := a.centres, comparisons := a.comparisons, F := a.F
    nonempty := card_pos.mp (by exact_mod_cast hf)
    inside := a.inside, a := 16/(β*m), ha := by positivity
    freq_bound := ?_
    B := 906*ε^2*m, b := 252*ε^2, δ := 32*(1200*ε^2)/β
    hδ := by positivity
    hb := by positivity
    budget := spread_budget hm hb _ a.edges a.ordinary_count a.overlap
    nn := a.nn, upper := ?_, total := ?_, rare := ?_, floor := ?_
    cap := fun e => weight_cap hm hb a.hB (a.bound e) hn a.edges a.hξ a.amount le_rfl }
  · intro i
    have hone : ((marginal a.F i).card:ℝ) ≤ 16*m^2 := by
      have hu : ((marginal a.F i).card:ℝ) ≤ 4*(N:ℝ)^2 := by exact_mod_cast marginal_bound a.F i
      nlinarith only [hu,pow_le_pow_left₀ hn.le a.edges 2]
    refine (div_le_div₀ (by positivity) hone (by positivity) a.size).trans ?_
    apply le_of_eq
    field_simp
    ring
  · intro i
    linarith only [a.upper i,a.error,sq_nonneg ε]
  · rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_left a.error (Nat.cast_nonneg (α:=ℝ) (Fintype.card ↥U))
    linarith only [h,a.total,mul_le_mul_of_nonneg_right a.slots (sq_nonneg ε)]
  · intro i hi
    linarith only [a.rare i hi,a.error]
  intro e ho
  have hM : 4/5*(906*ε^2*m) ≤ m*(1200*ε^2) := by
    linarith only [show 0 ≤ ε^2*m by positivity]
  refine (correction_cost hm hb a.small a.size a.hc a.hg a.hk
    (by linarith only [a.slots,hm] : (Fintype.card ↥U:ℝ) ≤ 5*m)
    (by positivity) (by positivity) hM).trans ?_
  have hr := correction_ratio hm hb he a.ratio
  exact hr.le.trans (le_trans (by linarith only [show 0 < ε/(32*m^2) by positivity])
    (a.uniform e ho))

theorem Counts.perfect (a : Counts p w x η U m β ε ξ B) (hl : LocalLoads p w η x)
    (hq : ∀ j, profile U j = quota r j) :
    ∃ u ∈ box ↥(paths U) (8*(B+5/(β*ξ))/N^2), loads (incidence U) u = 1 := by
  obtain ⟨d⟩ := ((a.design r).trial hl).repair_data a.hn
  exact d.perfect hq

end RandomTree.Placement
