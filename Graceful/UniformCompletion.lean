import Graceful.ListSupply

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

open Fractional Real
variable {N n : ℕ} {C ζ : ℝ}

/-- A balanced set has a fractional decomposition with bounded coefficients
and an integral packing with a balanced remainder. -/
def Covered (U : Finset (Slot N)) (C ζ : ℝ) :=
  (∃ w ∈ box ↥(paths U) (C/N^2), loads (incidence U) w = 1) ∧
  ∃ W ⊆ U, Tiled (bag (U \ W)) ∧
    (∀ j, profile W j = quota (profile W 0) j) ∧ (W.card:ℝ) ≤ 5*ζ*N

def UniformCompletion (q ξ ζ : ℝ) (x : Draw N → Hue) :=
  let K := cutoff N ξ
  ∀ U, Allowed K q (accuracy q) (Screen.domain N K) U x →
    ∀ r, (∀ j, profile U j = quota r j) →
      Covered U (finalCap q (accuracy q) ξ) ζ

theorem rounding {V : Finset (Slot N)} (hn : 0 < N) (hv : V.card ≤ 3*N)
    (hr : ∀ j, profile V j = quota n j) (hc : 0 < C) (hz : 0 < ζ)
    (ht : Rounding.threshold 1 5 (80*(9*C)) 1 (ζ/3) ≤ N)
    (hw : ∃ w ∈ box ↥(paths V) (C/N^2), loads (incidence V) w = 1) :
    Covered V C ζ := by
  have hz' (e : ↥(paths V)) : (block V e).card = 5 :=
    (within_card (legal e).1).trans (path_size e)
  have hp : (N:ℝ) ≤ ((3*N:ℕ):ℝ) := by exact_mod_cast (show N ≤ 3*N by omega)
  have ht' := ht.trans hp
  have hw' : ∃ w ∈ box ↥(paths V) ((9*C)/((3*N:ℕ):ℝ)^2), loads (incidence V) w = 1 := by
    rw [show (9*C)/((3*N:ℕ):ℝ)^2 = C/N^2 by
      push_cast
      have : 0 < (N:ℝ) := by positivity
      field_simp
      ring]
    exact hw
  obtain ⟨M,hm,hsz⟩ := round_perfect (block V) hz' (N:=3*N) (by omega)
    (by simpa using hv) (fun i j h => (block_pair V hn i j h).trans (by omega))
    (by positivity : 0 < 9*C) (by positivity : 0 < ζ/3) ht' hw'
  obtain ⟨hsub,hb,hm'⟩ := packed hm
  refine ⟨hw,V \ covered V M,sdiff_subset,?_,remaining_balance hr hsub hb,?_⟩
  · rw [sdiff_sdiff_eq_self hsub]; exact hb
  have hcard := card_sdiff_add_card_eq_card hsub
  rw [hm'] at hcard
  have hc' := congrArg (fun n : ℕ => (n:ℝ)) hcard
  rw [Fintype.card_coe] at hsz
  push_cast at hc' hsz
  linarith only [hc',hsz]

theorem uniform_bound (hq : 0 < q) (hp : 3*q < 1) (hx : RangeOK q ξ) (hz : 0 < ζ)
    (a : Size m (cutoff (m+1) ξ) q ξ (law q hq hp.le))
    {u v : Triple (m+1) → ℝ}
    (hw : IntegerPlan (m+1) (cutoff (m+1) ξ) (accuracy q) ξ
      (Screen.domain (m+1) (cutoff (m+1) ξ)) u v)
    (ht : Rounding.threshold 1 5 (80*(9*finalCap q (accuracy q) ξ)) 1 (ζ/3) ≤ ((m+1:ℕ):ℝ)) :
    prob (product fun _ : Index m => law q hq hp.le) (fun x => ¬UniformCompletion q ξ ζ x) ≤
      80*(m:ℝ)^2*exp (-(rate q ξ*m)) +
        20*((m+1:ℕ):ℝ)*exp (-(testScale q (accuracy q) ξ)^2*((m+1:ℕ):ℝ)/1024) := by
  refine le_trans (Prune.prob_split _ _ _ _ ?_)
    (add_le_add (a.failure rfl) (hw.simultaneous hq hp le_rfl))
  intro x hx'
  by_cases h : ListsAt (m+1) q ξ x
  · right
    intro hg
    apply hx'
    intro V hv j hj
    have ht' := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hv.1)).trans hw.marg.size
    have hh : V.card ≤ 3*(m+1) := by
      exact_mod_cast (show (V.card:ℝ) ≤ 3*((m+1:ℕ):ℝ) by linarith only [ht'])
    exact rounding (Nat.succ_pos _) hh hj (finalCap_pos hq (accuracy_pos hq) hx.1)
      hz ht (hg _ (h _ hv) j hj)
  exact .inl h

theorem uniform_limit (hq : 0 < q) (hp : 3*q < 1) (ht : q < 1/100)
    (hx : RangeOK q ξ) (hz : 0 < ζ) :
    Tendsto (fun N => prob (product fun _ : Draw N => law q hq hp.le)
      (fun x => ¬UniformCompletion q ξ ζ x)) atTop (𝓝 0) := by
  have hh := eventual_size hq ht hx (law_lower hq hp ht)
  have hs := testScale_pos hq (accuracy_pos hq) hx.1
  have ht' := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (Rounding.threshold 1 5 (80*(9*finalCap q (accuracy q) ξ)) 1 (ζ/3)))
  have hm : Tendsto (fun N : ℕ => N-1) atTop atTop :=
    tendsto_atTop.2 fun b => by filter_upwards [eventually_ge_atTop (b+1)] with n h;omega
  have hl := ((failure_limit hq hx.1).comp hm).add (Placement.failure_limit hs)
  rw [zero_add] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) hl ?_ ?_
  · filter_upwards with n
    unfold prob mean
    exact sum_nonneg fun x _ => mul_nonneg (Law.pos _ _) (by dsimp only;split <;> norm_num)
  filter_upwards [hm.eventually hh,Joint.intervalWeights q hq ht ξ hx,ht',eventually_ge_atTop 1]
    with n a hw hb hn
  obtain _|m := n
  · omega
  obtain ⟨u,v,h⟩ := hw
  exact uniform_bound hq hp hx hz a h hb

end RandomTree.Supply
