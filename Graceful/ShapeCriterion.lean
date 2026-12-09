import Graceful.ShapeAssembly

noncomputable section
namespace RandomTree.Shapes
open Finset Function SimpleGraph Prune Supply Supply.Box Screen Placement Colour Filter
open scoped Classical Topology
variable {k d : ℕ} {q : ℝ}

/-- We choose the maximum size t of a piece only after the required
fraction of retained vertices has been fixed. -/
theorem numbers {s : ℕ} (hsp : 0 < s) (heq : q = 1/(s:ℝ)) (hq : 0 < q) (hp : 3*q < 1) (hs : q < 1/100)
    (hc : CutBound q (law q hq hp.le) k k d) (L : ℕ) :
    ∃ (ξ δ A ε : ℝ) (t : ℕ), L ≤ t ∧ 0 < ξ ∧ ξ < tol q ∧ 0 < δ ∧ 0 ≤ A ∧ 0 < ε ∧
      ∀ᶠ m : ℕ in atTop, ∃ P : Parameters m k k d (law q hq hp.le) q ξ δ A ε t, P.r = (m+1)/s := by
  obtain ⟨σ,β,ξ,α,δ,γ,ε,M,t,R⟩ := choose_rates hc.pos hq
  have R' : Rates d q σ β ξ α δ γ ε M (t+L) :=
    { R with
      tp := R.tp.trans (by omega)
      dt := R.dt.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (by omega)) R.dp.le) }
  refine ⟨ξ,δ,3/γ,ε,t+L,by omega,R'.xp,R'.xs,R'.dp,div_nonneg (by norm_num) R'.gp.le,R'.ep,?_⟩
  filter_upwards [R'.rounded hc.pos hq] with m hm
  obtain ⟨r,n,D,B⟩ := hm
  have S := R'.space B
  have := S.room
  have := S.bound
  have := S.many
  exact ⟨⟨r,n,D,M,S.levels R'.mp,hc,B.big,by omega,by omega,B.size,
    R'.tp,β,R'.bm,R'.slack B hs,R'.limits B hq hp hs hc⟩,reciprocal_count hsp heq B.lo B.hi⟩

end RandomTree.Shapes
