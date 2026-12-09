import Graceful.IntegerPlan

noncomputable section
namespace RandomTree.Placement
open Finset Function Slot Fractional Colour
open scoped Classical
variable {N K : ℕ} {q ε ξ β η : ℝ} {V U : Finset (Slot N)} {u v : Triple N → ℝ}
    {x : Draw N → Hue} {O : Finset ↥U}

def byParent (P : Pools O) := (fiber (side U) 0).biUnion P.F

theorem byParent_size (P : Pools O) (ho : fiber (side U) 0 ⊆ O) :
    (profile U 0:ℝ)*P.ν ≤ (byParent P).card := by
  have hh : (↑(fiber (side U) 0) : Set ↥U).PairwiseDisjoint P.F := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro e he he'
    have hc := block_profile e 0
    rw [if_pos rfl] at hc
    exact hij (card_le_one.mp hc.le _ (mem_filter.mpr ⟨P.through i e he,(mem_filter.mp hi).2⟩)
      _ (mem_filter.mpr ⟨P.through j e he',(mem_filter.mp hj).2⟩))
  rw [byParent,card_biUnion hh,Nat.cast_sum,← side_size,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => P.plentiful i (ho hi)

theorem byParent_inside (P : Pools O) (ho : fiber (side U) 0 ⊆ O) :
    ∀ e ∈ byParent P, ordinary O e := by
  intro e he j hj
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
  by_cases hx : j = i
  · exact hx.symm ▸ ho hi
  exact P.other i e h j hj hx

/-- The colour and list counts on the edited sets, without a weight system. -/
structure Edited (x : Draw N → Hue) (K : ℕ) (q β ε ξ : ℝ)
    (V U : Finset (Slot N)) where
  hn : 0 < N
  sub : U ⊆ V
  y : Draw N → Hue
  D : Finset (Draw N)
  paint : encodes hn U y
  agree : ∀ j ∉ D, x j = y j
  edits : SparseEdits K (tolerance q ε) D
  O : Finset ↥U
  rare : ∀ i ∉ O, largeDiff N i.val
  P : Pools O
  amount : β*ξ*((N:ℝ)-1)^2 ≤ P.μ
  ordinary_count : q^4/10^5*((N:ℝ)-1)^2 ≤ P.ν
  overlap : P.R ≤ 4/β
  parents : q*((N:ℝ)-1)/2 ≤ (profile U 0:ℝ)
  T : Fin 3 → Finset ↥U
  c : ℕ
  k : ℕ
  g : ℕ
  hc : β*((N:ℝ)-1) ≤ c
  hk : β*((N:ℝ)-1) ≤ k
  hg : β*((N:ℝ)-1) ≤ g
  centres : ∀ j, (T j).card = c
  comparisons : ∀ i ∈ O, ∀ t ∈ T (side U i), g ≤ (common O k i t).card

def density5 (q : ℝ) := q^5/10^7
def accuracy (q : ℝ) := (density5 q)^4/10^9

theorem density_pos (hq : 0 < q) : 0 < density5 q := by unfold density5;positivity

theorem density_small (hq : 0 < q) (hp : 3*q ≤ 1) : density5 q ≤ 1 := by
  unfold density5
  linarith only [pow_le_one₀ hq.le (show q ≤ 1 by linarith) (n:=5)]

def Edited.counts (a : IntegerPlan N K ε ξ V u v)
    (d : Edited x K q (density5 q) ε ξ V U) (hq : 0 < q) (hp : 3*q ≤ 1)
    (he : ε ≤ accuracy q) (hη : η ≤ ε^2/5) :
    Counts (law q hq hp) (adjusted q (scaleW ε) (u+v)) x η U ((N:ℝ)-1)
      (density5 q) ε ξ (pathCap q ε ξ) := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast a.hn
  have hm := a.marg.hm
  have hε := a.marg.he
  have hx := a.hx
  have ho : fiber (side U) 0 ⊆ d.O := by
    intro i hi
    have ht := (mem_filter.mp hi).2
    by_contra hh
    have hl := d.rare i hh
    unfold side at ht
    cases hs : i.val <;> simp [hs,part,largeDiff] at ht hl
  refine {
    hn := d.hn, edges := by linarith
    slots := by
      rw [Fintype.card_coe]
      exact (Nat.cast_le.mpr (card_le_card d.sub)).trans a.marg.size
    hb := density_pos hq, small := density_small hq hp, he := hε, ratio := he
    hξ := hx, hB := (pathCap_pos hq hε hx).le
    y := d.y, D := d.D, paint := d.paint, agree := d.agree
    d := ε^2/5, hd := by positivity
    error := by linarith only [hη]
    edits := fun i r => a.edits hq d.edits r (draw d.hn i.val)
    O := d.O, P := d.P, amount := d.amount, ordinary_count := ?_, overlap := d.overlap
    T := d.T, c := d.c, g := d.g, k := d.k, hc := d.hc, hg := d.hg, hk := d.hk
    centres := d.centres, comparisons := d.comparisons
    F := byParent d.P, size := ?_, inside := byParent_inside d.P ho
    nn := fun z => div_nonneg (a.marg.nn z)
      (mul_nonneg (by positivity) (zero_le_one.trans a.marg.scale.1))
    upper := fun i => a.marg.upper hq hp i.val (d.sub i.property)
    total := a.marg.deficit hq hp d.sub
    rare := ?_
    uniform := ?_
    bound := fun z => (le_abs_self _).trans (a.bound hq z) }
  · refine le_trans ?_ d.ordinary_count
    unfold density5
    linarith only [mul_le_mul_of_nonneg_right (show q ≤ 1 by linarith)
      (show 0 ≤ q^4*((N:ℝ)-1)^2 by positivity),
      show 0 ≤ q^4*((N:ℝ)-1)^2 by positivity]
  · refine le_trans ?_ (byParent_size d.P ho)
    refine le_trans ?_ (mul_le_mul d.parents d.ordinary_count (by positivity) (by positivity))
    unfold density5
    linarith only [show 0 ≤ q^5*((N:ℝ)-1)^3 by positivity]
  · intro i hi
    have hr := d.rare i hi
    apply a.marg.rare hq hp _ _ (a.top _ (d.sub i.property) hr)
    cases hs : i.val <;> simp [hs,largeDiff,mult] at hr ⊢
  intro z _
  have hz := ((paths_iff d.paint z.val).mp z.property).1
  exact a.marg.uniform hq hp _ (a.lower z.val hz ((legal z).1.trans d.sub)) (by linarith)

end RandomTree.Placement
