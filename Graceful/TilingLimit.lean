import Graceful.ParentUpper

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

open Real

def Exact (ξ ρ : ℝ) (x : Index m → Hue) :=
  ∀ U, Close (cutoff (m+1) ξ) ρ U x → ∀ r,
    (∀ j, profile U j = quota r j) → Tiled (bag U)

theorem cutoff_small (hq : 0 < q) (ht : q < 1/100) (hx : 0 < ξ) (hx' : ξ < tol q)
    (hm : 100000 ≤ m) : 20*cutoff (m+1) ξ ≤ m := by
  have h0 : cutoff (m+1) ξ = ⌈ξ*m⌉₊ := by simp [cutoff]
  have hh : (100000:ℝ) ≤ m := by exact_mod_cast hm
  have hξ : ξ ≤ 1/100 := by
    linarith only [hx',(tol_bounds q).2.2.2,pow_le_one₀ hq.le (show q ≤ 1 by linarith) (n:=2)]
  rw [h0]
  exact_mod_cast (show 20*(⌈ξ*m⌉₊:ℝ) ≤ m by
    linarith only [hh,Nat.ceil_lt_add_one (show 0 ≤ ξ*m by positivity),
      mul_le_mul_of_nonneg_right hξ (Nat.cast_nonneg (α:=ℝ) m)])

theorem exact_bound {a μ σ : ℝ} (z : Size m (cutoff (m+1) ξ) q ξ p)
    (hp : p.mass 0 = q) (hx : ξ < tol q)
    (ha : Reserve.Share q (groupShare q) a) (hb : a < tol q*ξ/10^6)
    (hs : Reserve.Scale p q (groupShare q) a ξ μ σ) (hl : Reserve.Large q σ 0 (m+1)) :
    let P := product fun _ : Index m => p
    prob P (fun x => ¬Exact ξ (tol q) x) ≤
      80*(m:ℝ)^2*exp (-(rate q ξ*m)) +
      (prob P (fun x => ¬Reserve.Good p q σ x) +
      prob P (fun x => ¬UniformCompletion q ξ (σ/100) x)) := by
  let P := product fun _ : Index m => p
  let H := fun x : Index m → Hue => ¬Reserve.Good p q σ x ∨ ¬UniformCompletion q ξ (σ/100) x
  have hH : prob P H ≤ prob P (fun x => ¬Reserve.Good p q σ x) +
      prob P (fun x => ¬UniformCompletion q ξ (σ/100) x) :=
    Prune.prob_split _ _ _ _ (fun _ h => h)
  have hh := z.groups.both (z.upper_parents hp)
  have h1 : prob P (fails (cutoff (m+1) ξ) q
      (fun U => largeGroups q U ∧ 5*profile U 0 ≤ m+1)) ≤
      80*(m:ℝ)^2*exp (-(rate q ξ*m)) := by
    refine le_trans hh ?_
    have h2 : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by have := z.N;omega)
    push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  refine le_trans (Prune.prob_split _ _ _ H ?_) (add_le_add h1 hH)
  intro x hx'
  by_cases hh' : H x
  · exact .inr hh'
  left
  unfold H at hh'
  push_neg at hh'
  by_contra he
  apply hx'
  intro V hv r hr
  have hu : largeGroups q V ∧ 5*profile V 0 ≤ m+1 :=
    Classical.byContradiction fun hn => he ⟨V,hv.allowed z.positive,hn⟩
  have hsize : V.card ≤ m+1 := by
    have h3 := group_profile V
    have h4 := hu.2
    rw [hr 1,hr 2] at h3
    rw [hr 0] at h3 h4
    simp [quota] at h3 h4
    omega
  exact exact_paths z (cutoff_small z.positive z.small z.frac hx z.N) rfl ha hb hs hl
    hh'.1 hh'.2 hv hr hsize hu.1

theorem tiling_limit (hq : 0 < q) (hp : 3*q < 1) (ht : q < 1/100)
    (hx : 0 < ξ) (hx' : ξ < tol q) :
    Tendsto (fun m => prob (product fun _ : Index m => law q hq hp.le)
      (fun x => ¬Exact ξ (tol q) x)) atTop (𝓝 0) := by
  let P := law q hq hp.le
  have hmass : ∀ i, q ≤ P.mass i := law_lower hq hp ht
  have h0 : P.mass 0 = q := by simp [P,law]
  have hr := tol_range hq hx hx'
  have ht' := tol_pos hq
  obtain ⟨a,hb,ha⟩ := Reserve.small_share hq (groupShare_pos hq)
    (show 0 < tol q*ξ/10^6 by positivity)
  obtain ⟨μ,σ,_,hs⟩ := ha.scales (hq.trans_le (hmass 1)) hx zero_lt_one
  have hn : Tendsto (fun m : ℕ => m+1) atTop atTop := tendsto_atTop.2 fun b => by
    filter_upwards [eventually_ge_atTop b] with m hm;omega
  have hu := ((Reserve.good_limit hq hmass hs.pos).comp hn).add
    ((uniform_limit hq hp ht hr (show 0 < σ/100 by have := hs.pos;positivity)).comp hn)
  have hh := (failure_limit hq hx).add hu
  rw [zero_add,zero_add] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) hh
  · filter_upwards with m
    unfold prob mean
    exact sum_nonneg fun x _ => mul_nonneg (Law.pos _ _) (by dsimp only;split <;> norm_num)
  filter_upwards [eventual_size hq ht hr hmass,hn.eventually (Reserve.large hq hs.pos 0)] with m z hl
  exact exact_bound z h0 hx' ha hb hs hl

end RandomTree.Supply
