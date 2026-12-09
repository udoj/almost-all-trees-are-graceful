import Graceful.FiniteCosts

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}

variable {D T h : ℕ} {β η : ℝ}
def denom (m D T : ℕ) := ((plain m D T).card:ℝ)*D

structure Slack (m n D T r b : ℕ) (q β : ℝ) : Prop where
  plenty : (10:ℝ) ≤ b
  base : 0 ≤ β
  gap : β*orderR m ≤ b/4
  trim : 4*(2*T+5*D+1) ≤ b
  stars : T + 28*n ≤ b
  approx : (r:ℝ) ≤ q*orderR m
  round : q*orderR m ≤ r+1
  room : q < 1/100
  beta : β ≤ 1/100

theorem denom_size (hd : 0 < D) (m T) :
    denom m D T ≤ orderR m ∧ orderR m ≤ denom m D T + (2*T+5*D+1) := by
  obtain ⟨hu,hl⟩ := plain_size (m:=m) (T:=T) hd
  unfold denom orderR
  rw [mul_comm]
  constructor
  · exact_mod_cast (show D*(plain m D T).card ≤ m+1 by omega)
  exact_mod_cast (show m+1 ≤ D*(plain m D T).card + (2*T+5*D+1) by omega)

theorem Slack.bound (sl : Slack m n D T r b q β) (g : Geometry m D h j T)
    {x : ℝ} {c : ℕ} (hx : x ≤ 1) (hv : (c:ℝ) ≤ x*orderR m-b+3) :
    ratio m D T c ≤ x-β := by
  obtain ⟨ht,hu⟩ := denom_size g.width.pos m T
  have hd : 0 < denom m D T := by unfold denom;have := g.width.pos;have := plain_positive g;positivity
  have hn := mul_le_mul_of_nonneg_left ht sl.base
  have h' := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr ht)
  have hb : 4*(2*(T:ℝ)+5*D+1) ≤ b := by exact_mod_cast sl.trim
  change (c:ℝ)/denom m D T ≤ _
  rw [div_le_iff₀ hd]
  linarith only [h',hv,hu,hb,hn,sl.gap,sl.plenty]

theorem role0 (A B : Finset (V m)) : roleCount A B 0 = (A ∩ B).card := by
  simp [roleCount,ink,filter_mem_eq_inter]

theorem role1 (A B : Finset (V m)) : roleCount A B 1 = 0 := by
  have hh (i : V m) : ink B i ≠ 1 := by unfold ink;split <;> decide
  simp [roleCount,hh]

theorem role2 (A B : Finset (V m)) : roleCount A B 2 = (A \ B).card := by
  unfold roleCount;congr 1;ext v;simp [ink]

variable {G : SimpleGraph (V m)} {z : V m} {Λ : Layout G z k r s b K t}
    {W : FixedPart Λ n}

structure Retained (Λ : Layout G z k r s b K t) (q : ℝ) : Prop where
  kept : Kept Λ q
  surplus : (1-2*q)*orderR m-tol q/2000*orderR m ≤ (internal G Λ.forest.A).card

theorem Retained.fits (h : Retained Λ q) (hs : s = b) (sl : Slack m n D T r b q β)
    (g : Geometry m D (4+28*n) j T) (hq : 0 < q) (hp : 3*q < 1) :
    Fits Λ n D T (law q hq hp.le) β (tol q/2000) := by
  have hn : (0:ℝ) ≤ b := by positivity
  have hq' := sl.room
  have hb := sl.beta
  have ha := Λ.forest.parents
  have hc := Λ.forest.ordinary
  have hu := Λ.forest.upper
  rw [Λ.count] at ha hc hu
  have h₁ : ((Λ.forest.A ∩ Λ.sites.parents).card:ℝ)+b ≤ r := by exact_mod_cast ha
  have h₂ : ((Λ.forest.A \ Λ.sites.parents).card:ℝ)+3*r+b ≤ orderR m := by exact_mod_cast hc
  have h₃ : ((internal G Λ.forest.A).card:ℝ)+2*r+2*b ≤ orderR m := by exact_mod_cast hu
  have eq : Split.cap (law q hq hp.le) = 1-2*q := by rw [Split.cap_eq];rfl
  refine ⟨by have := sl.stars;omega,?_,?_,?_,?_⟩
  · intro c
    apply sl.bound g
    · fin_cases c <;> norm_num [law] <;> linarith only [hq,hq']
    fin_cases c
    · rw [show (⟨0,by decide⟩ : Hue) = 0 from rfl,role0]
      change _ ≤ q*orderR m - b + 3
      linarith only [h₁,sl.approx]
    · change (roleCount _ _ 1:ℝ) ≤ 2*q*orderR m-b+3
      rw [role1,Nat.cast_zero]
      have : (b:ℝ) ≤ r := by exact_mod_cast (show b ≤ r by omega)
      linarith only [this,sl.approx,hn]
    change (roleCount _ _ 2:ℝ) ≤ (1-3*q)*orderR m-b+3
    rw [role2];linarith only [h₂,sl.round]
  · change (11:ℝ)/12 ≤ 1-3*q-β;linarith
  · rw [eq]
    apply le_trans (sl.bound g (x:=1-2*q) (by linarith) (by linarith only [h₃,sl.round,hn]))
    exact sub_le_self _ sl.base
  rw [eq]
  have hd : 0 < denom m D T := by unfold denom;have := g.width.pos;have := plain_positive g;positivity
  change _ ≤ _ / denom m D T
  rw [le_div_iff₀ hd]
  have hr := h.surplus
  by_cases hh : 0 ≤ 1-2*q-tol q/2000
  · exact (mul_le_mul_of_nonneg_left (denom_size g.width.pos m T).1 hh).trans (by linarith only [hr])
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hh) hd.le).trans (Nat.cast_nonneg _)

end RandomTree.Supply.Box
