import Graceful.Rounding

noncomputable section
namespace RandomTree.Rounding
open Finset Real
open scoped Classical

theorem threshold_linear (r : ℕ) {k B D ε : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ B) :
    threshold r k B D ε ≤ (1+B) * threshold r k 1 D ε := by
  let T := 2*D/ε
  let L := exp (k*T)
  have hL : 0 ≤ L := (exp_pos _).le
  have hv : vertexErr k L (L*B) = B*vertexErr k L (L*1) := by unfold vertexErr;ring
  have hA : allowance r k L B ≤ (1+B)*allowance r k L 1 := by
    have he : (1+B)*allowance r k L 1 = allowance r k L B +
        (B*(1+r*goalErr k L)+r*vertexErr k L (L*1)) := by
      unfold allowance
      rw [hv]
      ring
    rw [he]
    exact le_add_of_nonneg_right (by unfold goalErr vertexErr;positivity)
  change T^2 * (exp ((L+1)*T) * _) ≤ (1+B) * (T^2 * (exp ((L+1)*T) * _))
  rw [mul_left_comm (1+B),mul_left_comm (1+B)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA (exp_pos _).le) (sq_nonneg _)

variable {V E J : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype J]
  {s : E → Finset V} {w : E → ℝ} {C : J → E → ℝ} {N k B D ε b : ℝ}

/-- Sum of squared pair weights over ordered pairs of distinct vertices. -/
def pairSquares (s : E → Finset V) (w : E → ℝ) :=
  ∑ i, ∑ j, if i = j then 0 else (link s w i j)^2

private def cost (s : E → Finset V) (w : E → ℝ) (e : E) :=
  ∑ i, ∑ j, if i = j then 0 else link s w i j * inc s i e * inc s j e

theorem sum_cost (s : E → Finset V) (w : E → ℝ) :
    (∑ e, w e * cost s w e) = pairSquares s w := by
  simp only [cost,pairSquares,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hij : i = j
  · simp [hij]
  simp only [if_neg hij,sq]
  conv_rhs =>
    arg 2
    unfold link load
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  ring

private theorem cost_ge (hw : ∀ e, 0 ≤ w e) (e : E) (i j : V) :
    (if i = j then 0 else link s w i j * inc s i e * inc s j e) ≤ cost s w e := by
  let f := fun u v => if u = v then 0 else link s w u v * inc s u e * inc s v e
  have hf (u v) : 0 ≤ f u v := by
    unfold f
    split
    · exact le_rfl
    have hl : 0 ≤ link s w u v :=
      load_nn s (fun a => mul_nonneg (hw a) (inc_nn s u a)) v
    exact mul_nonneg (mul_nonneg hl (inc_nn s _ e)) (inc_nn s _ e)
  exact (single_le_sum (f:=f i) (fun j _ => hf i j) (mem_univ j)).trans
    (single_le_sum (f:=fun u => ∑ v, f u v) (fun u _ => sum_nonneg fun v _ => hf u v)
      (mem_univ i))

variable [DecidableEq E]

/-- The pair bound in the input packing may be arbitrary. Only the sum of
squares enters the two size conditions. -/
theorem round_average (h : Packing s w N k B) (hd : 0 < D) (he : 0 < ε) (hb : 0 < b)
    (hc : ∀ j e, C j e ∈ Set.Icc (0:ℝ) D)
    (hn : (1+b*N) * threshold (Fintype.card J) k 1 D (ε/2) ≤ N)
    (hp : 2 * D * pairSquares s w ≤ b * ε * N) :
    ∃ M : Finset E, Matching s M ∧ ∀ j,
      |(∑ e ∈ M, C j e) - (∑ e, w e*C j e)| ≤ ε*N := by
  let u := fun e => if cost s w e ≤ b then w e else 0
  have hN : 0 < N := zero_lt_one.trans_le h.scale
  have hu (e) : u e ∈ Set.Icc (0:ℝ) (w e) := by
    unfold u
    split
    · exact ⟨h.nn e,le_rfl⟩
    exact ⟨le_rfl,h.nn e⟩
  have hc' (v) : load s u v ≤ 1 :=
    le_trans (sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hu e).2 (inc_nn s v e)) (h.cap v)
  have hp' (i j : V) (hij : i ≠ j) : link s u i j ≤ b*N/N := by
    rw [mul_div_cancel_right₀ _ hN.ne']
    by_cases hij' : link s w i j ≤ b
    · exact le_trans (sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hu e).2 (inc_nn s i e)) (inc_nn s j e)) hij'
    have hz : link s u i j = 0 := by
      apply sum_eq_zero
      intro e _
      by_cases hi : i ∈ s e
      · by_cases hj : j ∈ s e
        · have hh : link s w i j ≤ cost s w e := by
            simpa [hij,inc,hi,hj] using cost_ge (s:=s) h.nn e i j
          simp [u,show ¬cost s w e ≤ b from fun h' => hij' (hh.trans h')]
        simp [inc,hj]
      simp [inc,hi]
    exact hz.trans_le hb.le
  have pack : Packing s u N k (b*N) :=
    ⟨h.scale,h.size,h.rank_pos,by positivity,h.nonempty,h.rank,fun e => (hu e).1,hc',hp'⟩
  obtain ⟨M,hm,hj⟩ := round pack hd (by positivity : 0 < ε/2) hc
    ((threshold_linear _ (zero_le_one.trans h.rank_pos) (by positivity)).trans hn)
  refine ⟨M,hm,fun j => ?_⟩
  have le : (∑ e, u e*C j e) ≤ ∑ e, w e*C j e :=
    sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hu e).2 (hc j e).1
  have loss : b * ((∑ e, w e*C j e) - (∑ e, u e*C j e)) ≤ D * pairSquares s w := by
    rw [← sum_cost,← sum_sub_distrib,mul_sum,mul_sum]
    apply sum_le_sum
    intro e _
    by_cases hk : cost s w e ≤ b
    · have hz : 0 ≤ cost s w e := by
        have hy : (s e).Nonempty := h.nonempty e
        obtain ⟨i,_⟩ := hy
        simpa using cost_ge (s:=s) h.nn e i i
      simp only [u,if_pos hk,sub_self,mul_zero]
      exact mul_nonneg hd.le (mul_nonneg (h.nn e) hz)
    simp only [u,if_neg hk,zero_mul,sub_zero]
    calc
      _ ≤ cost s w e * (w e*D) := mul_le_mul (le_of_not_ge hk)
        (mul_le_mul_of_nonneg_left (hc j e).2 (h.nn e)) (mul_nonneg (h.nn e) (hc j e).1)
        (hb.le.trans (le_of_not_ge hk))
      _ = _ := by ring
  have hdiff : |(∑ e, u e*C j e) - ∑ e, w e*C j e| ≤ (ε/2)*N := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr le)]
    apply le_of_mul_le_mul_left _ hb
    linarith only [loss,hp]
  exact (abs_sub_le _ _ _).trans ((add_le_add (hj j) hdiff).trans_eq (by ring))

end RandomTree.Rounding
#check RandomTree.Rounding.round_average
#print axioms RandomTree.Rounding.round_average
