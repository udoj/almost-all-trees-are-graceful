import Graceful.Taken

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}

variable {D T M : ℕ} {A β η ε u : ℝ}
variable {G : SimpleGraph (V m)} {z : V m} {Λ : Layout G z k r s b K t}
    {W : FixedPart Λ n}

structure Limits (m n j D r b t d : ℕ) (p : Law Hue) (q A u ε : ℝ) : Prop where
  density : 0 < q
  small : q ≤ 1
  least : ∀ c, q ≤ p.mass c
  error_pos : 0 < ε
  error_le : ε ≤ 1
  atom : orderR m * (3/D) ≤ A
  room : 128*n+100 ≤ m+1
  start : 2000 ≤ 4+28*n
  depth : 4+28*n ≤ j
  small_j : j ≤ m
  initial : ((5+56*n:ℕ):ℝ) ≤ tol q*j/20
  count : |(r:ℝ)-orderR m*p.mass 0| ≤ tol q*j/100
  count_pos : 2*(r:ℝ) ≤ orderR m*p.mass 1+tol q*j/100
  upper : u ≤ tol q*j/1000
  pairs : 9*u ≤ (p.mass 1)^2*(((4+28*n)/840:ℕ):ℝ)
  split : (((m+1)/(t+1):ℕ):ℝ) ≤ u
  divide : u ≤ (((m+1)/d:ℕ):ℝ)
  total : waste m t D ε ≤ u
  free : b ≤ r

structure Kept (Λ : Layout G z k r s b K t) (q : ℝ) : Prop where
  vertices : (Λ.cut.C.card:ℝ) ≤ Λ.forest.A.card + tol q*m/1000
  edges : ((internal G Λ.cut.C).card:ℝ) ≤ (internal G Λ.forest.A).card + tol q*m/1000

theorem Limits.initial_count (l : Limits m n j D r b t d p q A u ε) (W : FixedPart Λ n) :
    (W.initial.X.pos.card:ℝ) ≤ tol q*j/20 :=
  (Nat.cast_le (α:=ℝ) |>.mpr W.initial.position_bound).trans l.initial

theorem Limits.loss (l : Limits m n j D r b t d p q A u ε) :
    need m (widthR t) (3/D) ε + ε*orderR m ≤ u :=
  (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 400*D)).trans l.total

theorem Limits.bound (l : Limits m n j D r b t d p q A u ε) :
    u ≤ tol q*m/1000 :=
  l.upper.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr l.small_j) (tol_pos l.density).le) (by norm_num))

theorem Limits.room_budget (l : Limits m n j D r b t d p q A u ε) :
    4*u ≤ tol q*j/2 ∧ 2*u ≤ tol q*j/100 ∧ tol q*m/1000 + u ≤ tol q*m/400 := by
  have hh := tol_pos l.density
  have hn : 0 ≤ tol q*j := by positivity
  have hm : 0 ≤ tol q*m := by positivity
  exact ⟨by linarith only [l.upper,hn],by linarith only [l.upper,hn],
    by linarith only [l.bound,hm]⟩

theorem Limits.window (l : Limits m n j D r b t d p q A u ε) {l' : ℕ} (hj : j ≤ l') :
    tol q/2000 * (RandomTree.Supply.window m j l').card + u ≤ tol q*l'/16 := by
  have hp := tol_pos l.density
  have hh : ((RandomTree.Supply.window m j l').card:ℝ) ≤ 2*l' := by
    have := l.start;have := l.depth
    exact_mod_cast ((window_size m j l').trans (show l'+1 ≤ 2*l' by omega))
  have hh' : tol q*j ≤ tol q*l' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hp.le
  linarith only [l.upper,hh',mul_le_mul_of_nonneg_left hh hp.le,show 0 ≤ tol q*l' by positivity]

namespace Pieces
variable (U : Pieces W) (J : Levels m D (4+28*n) j M) (ht : G.IsTree)
    (h : Operating W J p β (tol q/2000) ε)

theorem blend_bounds (l : Limits m n j D r b t d p q A u ε) :
    (U.blend p J ht h.width ε h.small).Bounds p q A ε j d := by
  obtain ⟨h₁,h₂,h₃⟩ := U.mix_loads J ht h
  refine ⟨by positivity,l.atom,l.error_pos,l.error_le,l.density,l.small,l.least,h₁,h₂,h₃,?_⟩
  linarith only [(U.mix_counts J ht h).1,l.loss,l.divide]

theorem blend_goals (l : Limits m n j D r b t d p q A u ε) (hc : Kept Λ q) :
    (U.blend p J ht h.width ε h.small).Goals p q u u ε j := by
  obtain ⟨hu,hv,he⟩ := l.room_budget
  obtain ⟨hv',hp',he'⟩ := U.mix_counts J ht h
  refine ⟨l.room,l.start,l.depth,l.initial_count W,l.count,l.count_pos,hu,
    by linarith only [l.pairs],?_,?_,?_,?_,?_⟩
  · have hr := Λ.forest.retain
    rw [Λ.count] at hr
    have hh := Nat.cast_le (α:=ℝ) |>.mpr hr
    simp only [Nat.cast_add] at hh
    linarith only [hp',hh,l.split,l.loss,hv]
  · linarith only [hc.vertices,hv',l.loss,he]
  · linarith only [hc.edges,he',l.loss,he]
  · let S := aboveRange m j \ W.initial.X.dif
    have hs (v) (hv : v ∈ S) :
        v ≤ m ∧ 0 < v ∧ 4+28*n ≤ m-v ∧ (1:ℝ) ≤ if m-v < j then 1 else Split.cap p-tol q/2000 := by
      obtain ⟨hh,hn⟩ := mem_sdiff.mp hv
      rw [W.initial.interval,mem_Icc] at hn
      obtain ⟨hi,hj⟩ := mem_filter.mp hh
      rw [mem_Icc] at hi
      rw [if_pos (by omega)]
      exact ⟨hi.2,hi.1,by omega,le_rfl⟩
    have ht' := U.taken J ht h 1 le_rfl hs
    have hl := l.total
    unfold waste at hl
    dsimp only
    unfold S at ht'
    linarith only [ht',hl]
  intro v hj hm
  have ha (i) (hi : i ∈ window m j v) :
      i ≤ m ∧ 0 < i ∧ 4+28*n ≤ m-i ∧
        Split.cap p-tol q/2000 ≤ if m-i < j then 1 else Split.cap p-tol q/2000 := by
    have h₁ := mem_Icc.mp (mem_filter.mp hi).1
    have := l.depth
    rw [if_neg (by omega)]
    exact ⟨by omega,h₁.1,by omega,le_rfl⟩
  have hcap : Split.cap p-tol q/2000 ≤ 1 := by
    rw [Split.cap_eq];linarith only [p.pos 1,tol_pos l.density]
  have hv := U.taken J ht h _ hcap ha
  rw [Split.cap_eq] at hv
  have hl := l.total
  unfold waste at hl
  linarith only [hv,hl,l.window hj]

end Pieces

end RandomTree.Supply.Box
