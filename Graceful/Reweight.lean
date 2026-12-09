import Graceful.ColourPacking

noncomputable section
namespace RandomTree.Restricted
open Finset Colour Rounding Real
open scoped Classical
variable {V E A J : Type} [DecidableEq V] [DecidableEq A] [Fintype V]
  [Fintype E] [Fintype A] [Fintype J]
  {s : E → Finset V} {a : E → V → A} {w : E → ℝ} {P : V → Law A}
  {C : J → E → ℝ} {N B p D δ : ℝ} {k : ℕ}

def chance (s : E → Finset V) (a : E → V → A) (P : V → Law A) (e : E) :=
  ∏ v ∈ s e, (P v).mass (a e v)
def rescale (s : E → Finset V) (a : E → V → A) (w : E → ℝ) (P : V → Law A) (e : E) :=
  w e / chance s a P e
def request (s : E → Finset V) (a : E → V → A) (w : E → ℝ) (i : V) (b : A) :=
  ∑ e, if i ∈ s e ∧ a e i = b then w e else 0

structure Model (s : E → Finset V) (a : E → V → A) (w : E → ℝ) (P : V → Law A)
    (N : ℝ) (k : ℕ) (B p δ : ℝ) : Prop where
  scale : 1 ≤ N
  size : (Fintype.card V:ℝ) ≤ N
  rank_pos : 1 ≤ k
  pair_nn : 0 ≤ B
  margin : 0 < δ
  positive : 0 < p
  small : p ≤ 1
  nonempty : ∀ e, (s e).Nonempty
  rank : ∀ e, (s e).card ≤ k
  nn : ∀ e, 0 ≤ w e
  pair : ∀ i j, i ≠ j → link s w i j ≤ B/N
  lower : ∀ e, ∀ i ∈ s e, p ≤ (P i).mass (a e i)
  demand : ∀ i b, request s a w i b ≤ (1-δ)*(P i).mass b

theorem Model.probability (h : Model s a w P N k B p δ) (e : E) :
    p^k ≤ chance s a P e := by
  refine (pow_le_pow_of_le_one h.positive.le h.small (h.rank e)).trans ?_
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => h.positive.le) (h.lower e)

theorem Model.bounds (h : Model s a w P N k B p δ) (e : E) :
    0 ≤ rescale s a w P e ∧ rescale s a w P e ≤ (p^k)⁻¹ * w e := by
  have hp : 0 < p^k := pow_pos h.positive _
  refine ⟨div_nonneg (h.nn e) (hp.le.trans (h.probability e)),?_⟩
  rw [mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (h.nn e) hp (h.probability e)

theorem Model.expected (h : Model s a w P N k B p δ) :
    nominal s a (rescale s a w P) P = w := by
  funext e
  exact div_mul_cancel₀ (w e) ((pow_pos h.positive k).trans_le (h.probability e)).ne'

theorem Model.load (h : Model s a w P N k B p δ) (i : V) : Rounding.load s w i ≤ 1 := by
  have hh := sum_le_sum (s:=univ) (fun b _ => h.demand i b)
  rw [← mul_sum,(P i).total,mul_one] at hh
  refine le_trans ?_ (hh.trans (sub_le_self _ h.margin.le))
  unfold request
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  by_cases hi : i ∈ s e <;> simp [hi,inc,eq_comm]

theorem Model.one_forecast (h : Model s a w P N k B p δ) (i : V) (b : A) :
    forecast P (testAt s a (rescale s a w P) i b) ≤ 1-δ := by
  by_cases hp : 0 < (P i).mass b
  · apply le_of_mul_le_mul_right _ hp
    refine le_trans (le_of_eq ?_) (h.demand i b)
    rw [forecast,sum_mul]
    apply sum_congr rfl
    intro e _
    simp only [testAt]
    split
    next he =>
      rw [mul_assoc,← he.2,prod_erase_mul _ _ he.1]
      exact congrFun h.expected e
    simp
  have hz (e : E) : ¬ (i ∈ s e ∧ a e i = b) := by
    rintro ⟨hi,rfl⟩
    exact hp (h.positive.trans_le (h.lower e i hi))
  have hd := h.demand
  have hde : 0 ≤ 1-δ := by
    have hh := sum_le_sum (s:=univ) (fun b _ => hd i b)
    rw [← mul_sum,(P i).total,mul_one] at hh
    refine le_trans ?_ hh
    exact sum_nonneg fun _ _ => sum_nonneg fun e _ => by split <;> first | exact h.nn _ | exact le_rfl
  simpa [forecast,testAt,hz] using hde

def enlarged (p : ℝ) (k : ℕ) (B D : ℝ) := (p^k)⁻¹ * (B+D)

theorem Model.slack (h : Model s a w P N k B p δ) (hd : 0 < D) :
    Slack s a (rescale s a w P) P N k (enlarged p k B D) (p^k)⁻¹ δ := by
  have hn := zero_lt_one.trans_le h.scale
  have hp := h.positive
  have hb := h.pair_nn
  have hl : 0 < (p^k)⁻¹ := by positivity
  have hw (e : E) := (h.bounds e).2
  refine ⟨h.scale,h.size,by exact_mod_cast h.rank_pos,by unfold enlarged;positivity,
    h.margin,h.nonempty,fun e => by exact_mod_cast h.rank e,fun e => (h.bounds e).1,
    ?_,?_,h.one_forecast⟩
  · intro i
    exact (load_dom s hw i).trans (mul_le_of_le_one_right hl.le (h.load i))
  intro i j hij
  have hh (e : E) : rescale s a w P e * inc s i e ≤ (p^k)⁻¹ * (w e * inc s i e) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw e) (inc_nn _ _ _)
  refine (load_dom s hh j).trans ?_
  rw [enlarged,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((h.pair i j hij).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right hd.le) hn.le)) hl.le

variable [DecidableEq E]

theorem restrict_and_round (h : Model s a w P N k B p δ) (hd : 0 < D)
    (hc : ∀ j e, C j e ∈ Set.Icc (0:ℝ) D)
    (hn : threshold (Fintype.card J) k (enlarged p k B D) D δ ≤ N) :
    prob (product P) (fun y => ¬ Succeeds s a w C N δ y) ≤
      ((Fintype.card V:ℝ)*Fintype.card A + Fintype.card J)*2*
        exp (-(δ^2)*N/(2*(enlarged p k B D)^2)) := by
  have hu := mul_le_mul_of_nonneg_left (show D ≤ B+D from le_add_of_nonneg_left h.pair_nn)
    (inv_nonneg.mpr (pow_nonneg h.positive.le k))
  have hh := coloured_rounding (h.slack hd) hd hu hc hn
  rw [h.expected] at hh
  exact hh

end RandomTree.Restricted
