import Graceful.TrialData
import Graceful.LocalLoads

/-! An uncoloured trial fixes all the path weights before the colours
are drawn. The sets of slots and the edits may be chosen afterwards. -/
noncomputable section
namespace RandomTree.Placement
open Finset Function Slot Fractional Colour Real
open scoped Classical
variable {N r : ℕ} {U : Finset (Slot N)} {C η ε B : ℝ}
  {x : Draw N → Hue} {w : Triple N → ℝ} {p : Law Hue}

def nominalLoad (p : Law Hue) (w : Triple N → ℝ) (i : Slot N) :=
  (∏ r, p.mass (colour r)) * raw w i / p.mass (tint i)

structure Design (p : Law Hue) (w : Triple N → ℝ) (x : Draw N → Hue)
    (η : ℝ) (U : Finset (Slot N)) (r : ℕ) (C : ℝ) where
  hn : 0 < N
  y : Draw N → Hue
  D : Finset (Draw N)
  paint : encodes hn U y
  agree : ∀ j ∉ D, x j = y j
  d : ℝ
  hd : 0 ≤ d
  local_edits : ∀ i : ↥U, ∀ r, ∑ j ∈ D, exposure (trials w (r,draw hn i.val)) j ≤ d
  O : Finset ↥U
  P : Pools O
  T : Fin 3 → Finset ↥U
  c : ℕ
  k : ℕ
  g : ℕ
  hc : 0 < c
  hk : 0 < k
  hg : 0 < g
  centres : ∀ j, (T j).card = c
  comparisons : ∀ i ∈ O, ∀ t ∈ T (side U i), g ≤ (common O k i t).card
  F : Finset (PathIn U)
  nonempty : F.Nonempty
  inside : ∀ e ∈ F, ordinary O e
  a : ℝ
  ha : 0 ≤ a
  freq_bound : ∀ i, freq F i ≤ a
  B : ℝ
  b : ℝ
  δ : ℝ
  hδ : 0 ≤ δ
  hb : 0 ≤ b
  budget : B*(80*N/P.ν)+b*P.R ≤ δ
  nn : ∀ e, 0 ≤ w e
  upper : ∀ i : ↥U, nominalLoad p w i.val + 5*(η+d) ≤ 1
  total : ∑ i : ↥U, (1 - nominalLoad p w i.val + 5*(η+d)) ≤ B
  rare : ∀ i ∉ O, 1 - nominalLoad p w i.val + 5*(η+d) ≤ b
  floor : ∀ e, ordinary O e →
    (4/5*B)*(F.card:ℝ)⁻¹ + (δ+(4/5*B)*a)*(((c:ℝ)*g*k)⁻¹*(2*(Fintype.card ↥U:ℝ))*6) ≤ w e.val
  cap : ∀ e, 2*(w e + 5/P.μ) ≤ C/N^2

def Design.trial (d : Design p w x η U r C) (h : LocalLoads p w η x) : TrialData U r C where
  O := d.O
  P := d.P
  T := d.T
  c := d.c
  k := d.k
  g := d.g
  hc := d.hc
  hk := d.hk
  hg := d.hg
  centres := d.centres
  comparisons := d.comparisons
  F := d.F
  nonempty := d.nonempty
  inside := d.inside
  a := d.a
  ha := d.ha
  freq_bound := d.freq_bound
  u e := w e.val
  B := d.B
  b := d.b
  δ := d.δ
  hd := d.hδ
  hb := d.hb
  budget := d.budget
  nn e := d.nn e.val
  submatch i := by
    have hh := (abs_le.mp (h d.hn U d.y d.paint d.D d.agree i d.d d.hd (d.local_edits i))).2
    apply le_trans _ (d.upper i)
    unfold nominalLoad incidence
    linarith only [hh]
  total := by
    apply le_trans _ d.total
    apply sum_le_sum
    intro i _
    have hh := (abs_le.mp (h d.hn U d.y d.paint d.D d.agree i d.d d.hd (d.local_edits i))).1
    unfold shortfall nominalLoad incidence
    linarith only [hh]
  rare i hi := by
    have hh := (abs_le.mp (h d.hn U d.y d.paint d.D d.agree i d.d d.hd (d.local_edits i))).1
    apply le_trans _ (d.rare i hi)
    unfold shortfall nominalLoad incidence
    linarith only [hh]
  floor := d.floor
  cap e := d.cap e.val

end Placement

open Placement Colour SimpleGraph Real
open scoped Classical
variable {N : ℕ} {G : SimpleGraph (Fin N)} {z : Fin N} {p : Law Hue}
  {w : Triple N → ℝ} {x : Draw N → Hue} {η ε B : ℝ}

end RandomTree
