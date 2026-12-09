import Graceful

/-! Proof of the theorem for uniform unrooted isomorphism classes.
The source of this file follows the end of the typeset article. -/
noncomputable section
open Filter Finset SimpleGraph
open scoped Classical Topology
namespace Unrooted
open RandomTree RandomTree.Shapes RandomTree.Prune

namespace Matching
open Slot Prune.Periodic
open Finset Function SimpleGraph Prune Supply Supply.Box Screen Placement Colour Filter
open scoped Classical Topology
variable {m k t r b d n c : ℕ} {G : SimpleGraph (V m)} {z : V m}
    {Λ : Layout G z k r b b (m+1) t} {W : FixedPart Λ n}
    {q δ ξ u a A ε : ℝ} {p : Law Hue}
    {E J : Type} [Fintype E] [Fintype J] {C : Catalogue Λ E} {F : First C p d J}


/-- What the greedy argument needs from the matching argument. The same
partial labelling and the same two sets must work for every extension. -/
structure Prepared (Λ : Layout G z k r b b (m+1) t) where
  Y : Finset (V m)
  f : V m → V m
  P : Finset (V m)
  D : Finset ℕ
  valid : Valid G Y f
  inside : Y ⊆ Λ.cut.C
  start : Λ.first.A ⊆ Y
  agrees : Set.EqOn f Λ.first.f ↑Λ.first.A
  wherePlaced : Y ⊆ Λ.first.A ∪ Λ.forest.A ∪ zone G 2 (Λ.sites.parents ∪ Λ.sites.stars)
  missed : Λ.forest.A.card - Y.card ≤ b
  components : whole G Λ.forest.A Y
  positions : Disjoint P (Y.image f)
  differences : Disjoint D (lengths G Y f)
  enough : Enough P D k (Prune.factor k*b)
  paths : ∀ g, Extension G Y Λ.cut.C f g P D →
    Tiled (demand (Λ.sites.parents.image g) (univ \ Λ.cut.C.image g)
      (Icc 1 ((m+1)-1) \ lengths G Λ.cut.C g))

/-- Remove a balanced collection of paths, solve the remainder and take the union. -/
theorem path_partition {x : Index m → Hue} {M : Matched Λ d x} {A : Assigned M}
    (hq : 0 < q) (hj : 20*cutoff (m+1) ξ ≤ m) (hx : Ready k p q ξ δ x)
    (ha : FirstBounds W.initial M p q (δ*orderR m) (cutoff (m+1) ξ)) (Y : Filled A.next) :
    Tiled (demand (filledCore Y).A (filledCore Y).P (filledCore Y).D) := by
  have h := ha.corrections hq hj Y
  obtain ⟨B,hB,hb,hc⟩ := h.correct hq hj hx.2.2.1.2.1 hx.2.2.2
  have hrem := hx.1 _ hc _ (remaining_balance (filled_balance Y) hB hb)
  have he : bag ((filledCore Y).resources \ B) + bag B = bag (filledCore Y).resources := sum_sdiff hB
  rw [(filledCore Y).bag_resources,← he]
  exact hrem.add hb

theorem prepare_first
    (ht : G.IsTree) (hd : (m+1)/d = b)
    (hs : Prune.factor k*b ≤ supply p k (m+1))
    (hq : 0 < q) (hj : 20*cutoff (m+1) ξ ≤ m) (hy : Usual m k p q ξ δ)
    (hw : Weighted W F q (δ*orderR m) u (cutoff (m+1) ξ))
    (hc : ∀ e, whole G Λ.forest.A (C.X e).A) (hf : F.failure ≤ 1/4) :
    Nonempty (Prepared Λ) := by
  let P := product fun _ : Index m => p
  let ok := fun x => F.good x ∧ Supply.Typical p q (cutoff (m+1) ξ) x
  have hbad : prob P (fun x => ¬ok x) ≤ 1/4 + 1/4 := by
    refine (prob_split _ _ _ _ ?_).trans (add_le_add (F.failure_le.trans hf) hy.1)
    intro x hx
    by_cases hg : F.good x
    · exact Or.inr fun hy' => hx ⟨hg,hy'⟩
    exact Or.inl hg
  have hpos : 1/2 ≤ prob P ok := by linarith only [prob_either P ok,hbad]
  by_contra no
  apply not_le_of_gt hy.2
  refine hpos.trans (prob_le _ ?_)
  intro x hx hx'
  obtain ⟨B,M,g⟩ := hw.choose hx.1
  have ha := g.first_bounds hw hq hj hx.2
  obtain ⟨A⟩ := assign M ha.active
  apply no
  have hwhole : whole G Λ.forest.A A.next.A := by
    intro i hi hi' v hv he
    rcases mem_union.mp (A.only hi) with hi|hi
    · exact A.contains (whole_chosen g hc i hi hi' v hv he)
    exact (Λ.free_far i hi' i hi (Near.refl _)).elim
  have hmiss := A.next.missed
  rw [hd] at hmiss
  refine ⟨⟨A.next.A,A.next.f,openPos x,openDiff x,A.next.valid,A.next.inside,
    A.next.start,A.next.agrees,A.next.wherePlaced,hmiss,hwhole,A.next.positions,
    A.next.differences,?_,?_⟩⟩
  · exact fun D hD => lt_of_le_of_lt hs (hx'.2.1 D hD)
  · intro g' hg
    have hz : (g' z).val = 0 := by
      rw [hg.agree (A.next.start Λ.first.mark),A.next.agrees Λ.first.mark,Λ.first.zero]
    exact path_partition (A:=A) hq hj hx' ha
      ⟨g',hg,hz,Λ.cut.balance ht hz hg.ok.inj hg.ok.diff⟩

theorem prepare_family {I : Type} [Fintype I] {L : ℕ} {B : Family W I a L}
    (ht : G.IsTree) (hd : (m+1)/d = b)
    (hs : Prune.factor k*b ≤ supply p k (m+1))
    (hq : 0 < q) (hj : 20*cutoff (m+1) ξ ≤ m) (hy : Usual m k p q ξ δ)
    (hw : B.Bounds p q A ε (cutoff (m+1) ξ) d)
    (hg : B.Goals p q (δ*orderR m) u ε (cutoff (m+1) ξ))
    (hc : ∀ i, whole G Λ.forest.A (B.part i))
    (hgrid : m ≤ c*cutoff (m+1) ξ) (hl : Large m L c q A ε) :
    Nonempty (Prepared Λ) := by
  have hm : 20 ≤ m := by have := hg.room;omega
  have hh := (hw.convert hl hg hgrid).weighted hm hj
  exact prepare_first ht hd hs hq hj hy hh (fun e => hc e.1.val.1) hl.2

theorem prepare_numbers {hq : 0 < q} {hp : 3*q < 1}
    (P : Parameters m k k d (law q hq hp.le) q ξ δ A ε t)
    (ht : G.IsTree) (hk : 10 ≤ k)
    (Λ : Layout G z k P.r ((m+1)/d) ((m+1)/d) (m+1) t) (h : Control Λ)
    (hj : 20*cutoff (m+1) ξ ≤ m) (hy : Usual m k (law q hq hp.le) q ξ δ)
    (hgrid : m ≤ c*cutoff (m+1) ξ) (hl : Large m (widthR t) c q A ε) :
    Nonempty (Prepared Λ) := by
  let b := (m+1)/d
  let p := law q hq hp.le
  have hlm := P.limits
  obtain ⟨W⟩ := fixed_part Λ ht P.nonempty hlm.room P.many
  obtain ⟨U⟩ := pieces_exist W ht hlm.room
  obtain ⟨hm,hc⟩ := funds (m:=m) P.cuts hq
  have hb : 1 ≤ b := (Nat.le_div_iff_mul_le P.cuts.pos).mpr (by rw [one_mul];exact P.big)
  let i : Fin P.M := ⟨0,P.levels.num⟩
  have hr := retained h ht hk hb (P.slack i).approx hq P.tree_size hc
  have ho : Operating W P.levels p P.beta (tol q/2000) ε :=
    ⟨(P.levels.geom i).width,fun l => hr.fits rfl (P.slack l) (P.levels.geom l) hq hp,
      hlm.error_pos.le,hlm.error_le,P.betas,div_nonneg (tol_pos hq).le (by norm_num)⟩
  exact prepare_family (d:=d) ht rfl hm hq hj hy (U.blend_bounds P.levels ht ho hlm)
    (U.blend_goals P.levels ht ho hlm hr.kept)
    (fun e => whole_parts U (U.owner e.2)) hgrid hl


/-- A bounded number of earlier neighbours suffices, even at vertices of high degree. -/
theorem complete (ht : G.IsTree) (hk : 10 ≤ k) (hc : Control Λ)
    (hb : 1 ≤ b) (prep : Prepared Λ) : CoversFrom G z (m+1) := by
  have ho := next_order ht hk hc prep.components prep.wherePlaced
  have hsize : Λ.cut.C.card-prep.Y.card ≤ cap k b+b := by
    have := prep.missed
    have := hc.loss
    omega
  have hu := spend hb ho prep.inside hsize
  obtain ⟨g,hg⟩ := greedy prep.valid prep.inside ho prep.positions prep.differences
    (fun D hD => lt_of_le_of_lt hu (prep.enough D hD))
  have hz : (g z).val = 0 := by
    rw [hg.agree (prep.start Λ.first.mark),prep.agrees Λ.first.mark,Λ.first.zero]
  obtain ⟨f,_,hf,he⟩ := Tiled.finish (Λ.cut.core g hz) ht (prep.paths g hg)
  exact ⟨f,hf,hits_iff.mpr he⟩

/-- One prescribed path count suffices. The divisor d is independent of L. -/
theorem placement (k : ℕ) (hk : 10 ≤ k) (s : ℕ) (hs : 100 < s) :
    ∃ d : ℕ, s ≤ d ∧ ∀ L : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ (G : SimpleGraph (Fin N)) (z : Fin N), G.IsTree → Fork G z →
      (∃ (W : Finset (Fin N)) (S : Sites G z k (N/s) (N/d)),
        Region G z W L k ∧ N-W.card ≤ N/d ∧ S.parents ⊆ W) → CoversFrom G z N := by
  have hsp : 0 < s := by omega
  let q : ℝ := 1/(s:ℝ)
  have hq : 0 < q := by unfold q; positivity
  have hs' : q < 1/100 :=
    one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast hs : (100:ℝ) < (s:ℝ))
  have hp : 3*q < 1 := by linarith
  obtain ⟨d,hsd,hc⟩ := choose_divisor k s hsp hq hp hs' rfl
  refine ⟨d,hsd,?_⟩
  intro L
  obtain ⟨ξ,δ,A,ε,t,hL,hx,hx',hd,hA,he,h⟩ := numbers hsp rfl hq hp hs' hc L
  obtain ⟨c,hgrid⟩ := uniform_grid hx
  let p := law q hq hp.le
  have hu := (tendsto_order.mp (Supply.typical_limit p hq hx)).2 (1/4) (by norm_num)
  have hv := (tendsto_order.mp (ready_limit k hq hp hs' hx hx' hd)).2 (1/2) (by norm_num)
  have hw := large_eventually hq hA he (widthR t) c
  obtain ⟨u,hu'⟩ := eventually_atTop.1 (h.and (hw.and (hu.and hv)))
  filter_upwards [eventually_ge_atTop (u+100001)] with N hn
  obtain _|m := N
  · omega
  obtain ⟨⟨P,hP⟩,hl,hy,hf⟩ := hu' m (by omega)
  intro G z ht hfork hreg
  rw [← hP] at hreg
  obtain ⟨W,S,hW,hlo,hsub⟩ := hreg
  obtain ⟨Λ,hΛ⟩ := make_layout ht hfork (by omega) hW hlo S hsub P.limits.free hL
  obtain ⟨prep⟩ := prepare_numbers (hp:=hp) P ht hk Λ hΛ (cutoff_small hq hs' hx hx' (by omega))
    ⟨hy.le,hf⟩ (hgrid m) hl

  have hb : 1 ≤ (m+1)/d := (Nat.le_div_iff_mul_le P.cuts.pos).mpr (by rw [one_mul];exact P.big)
  exact complete ht hk hΛ hb prep

end Matching

variable {T : Type} (S : Species T) {r : ℝ}

/-- A bad rooted tree cannot pass both tests at a root with the initial configuration. -/
theorem two_tests (a : ℕ) (ha : 1 ≤ a) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ L : ℕ, ∃ N₀ : ℕ, ∀ x : T,
      N₀ ≤ S.size x → S.size x ≤ a * S.hits (S.stem 12) x →
      d * S.delay L 3 x ≤ S.size x → ¬ S.Block x := by
  let s := 101*a
  have hsa : 3*a ≤ s := by unfold s; omega
  have hs : 100 < s := by unfold s; omega
  obtain ⟨d,hd,h⟩ := Matching.placement 10 (by decide) s hs
  have hd' : 1 ≤ d := by omega
  refine ⟨d,hd',?_⟩
  intro L
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (h L)
  refine ⟨N₀,?_⟩
  rintro x hn hfreq hsmall ⟨N,G,v,ht,hrep,hf,hbad⟩
  have he : S.size x = N := by
    obtain ⟨R,f,hc,rfl⟩ := hrep
    exact hc.root_size
  rw [he] at hn hfreq hsmall
  have hlow : S.delay L 3 x ≤ N/d :=
    (Nat.le_div_iff_mul_le hd').mpr (by rw [mul_comm]; exact hsmall)
  apply hbad
  apply hN₀ N hn G v ht hf
  apply S.region_sites ht hrep (by decide) hlow
  have hh : N/d ≤ N/s := Nat.div_le_div_left hd (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a from ha)
  calc
    a*(N/s+2*(N/d)) ≤ a*(3*(N/s)) := Nat.mul_le_mul_left _ (by omega)
    _ = (3*a)*(N/s) := by ring
    _ ≤ s*(N/s) := Nat.mul_le_mul_right _ hsa
    _ ≤ N := Nat.mul_div_le _ _
    _ ≤ a*S.hits (S.stem 12) x := hfreq

/-- Finite total weight at an argument strictly larger than r. -/
def Rare (r : ℝ) (P : T → Prop) : Prop :=
  ∃ z : ℝ, r < z ∧ Summable (fun x => if P x then z ^ S.size x else (0:ℝ))

/-- The penalty for each occurrence of H is one half. -/
theorem few_copies (hr : 0 < r) (hr' : r ≤ 1/2)
    (hs : Summable (fun x : T => r ^ S.size x)) (hm : (∑' x : T, r ^ S.size x) ≤ 1)
    (H : T) : ∃ a : ℕ, 1 ≤ a ∧ Rare S r (fun x => a * S.hits H x < S.size x) := by
  obtain ⟨u,hu,hs'⟩ := S.hit_summable hr hr' hs hm H
  obtain ⟨z,hrz,hzu⟩ := exists_between hu
  have hu' := hr.trans hu
  have hz := hr.trans hrz
  have hq := div_pos hz hu'
  have hq' : z/u < 1 := (div_lt_one hu').mpr hzu
  obtain ⟨a,ha⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/2) hq'
  have ha' : 1 ≤ a := by
    by_contra! h
    norm_num [show a = 0 by omega] at ha
  refine ⟨a,ha',z,hrz,hs'.of_nonneg_of_le ?_ ?_⟩
  · intro x; split <;> positivity
  intro x
  split
  next hx =>
    have h := pow_le_pow_of_le_one hq.le hq'.le hx.le
    rw [pow_mul] at h
    have hh := h.trans (pow_le_pow_left₀ (by positivity) ha.le _)
    rw [div_pow] at hh
    exact (div_le_iff₀' (pow_pos hu' _)).mp hh
  exact (S.hit_pos H hu' x).le

/-- A single exponential weight works for all sufficiently large cutoffs
and each finite delay. The sums themselves may depend on the delay. -/
theorem many_visits (hr : 0 < r) (hr' : r ≤ 1/2)
    (hs : Summable (fun x : T => r ^ S.size x)) (hm : (∑' x : T, r ^ S.size x) ≤ 1)
    (d : ℕ) : ∃ y : ℝ, r < y ∧ ∀ᶠ L : ℕ in atTop, ∀ j : ℕ,
      Summable (fun x => if S.size x < d * S.delay L j x then y ^ S.size x else (0:ℝ)) := by
  obtain ⟨z,a,b,hz,_,ha,hb,hza,hy,hpow,hl,hB⟩ := S.choose_tilt hr hr' hs hm d
  refine ⟨z*b,hy,?_⟩
  filter_upwards [S.finite_stop hz ha hza hl hB] with L hL
  intro j
  refine (S.delay_sum hz ha.le hza hL.1 j).of_nonneg_of_le ?_ ?_
  · intro x; split <;> positivity
  intro x
  split
  next h =>
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz.le _)
    have he := pow_le_pow_right₀ hb.le h.le
    rw [pow_mul] at he
    exact he.trans (pow_le_pow_left₀ (by positivity) hpow _)
  exact S.wt_nonneg hz ha.le _ _

/-- First deal with the two exceptional events, then restore the deleted vertices. -/
theorem bad_roots (hr : 0 < r) (hr' : r ≤ 1/2)
    (hs : Summable (fun x : T => r ^ S.size x)) (hm : (∑' x : T, r ^ S.size x) ≤ 1) :
    Rare S r S.Bad := by
  obtain ⟨a,ha,y,hy,hfreq⟩ := few_copies S hr hr' hs hm (S.stem 12)
  obtain ⟨d,_,hd⟩ := two_tests S a ha
  obtain ⟨w,hw,hw'⟩ := many_visits S hr hr' hs hm d
  obtain ⟨L,hL⟩ := hw'.exists
  have hvisit := hL 3
  obtain ⟨N,hN⟩ := hd L
  let z := min (min y w) (3/5)
  have hz : r < z := lt_min (lt_min hy hw) (by linarith)
  have hz₀ := hr.trans hz
  have hzy : z ≤ y := (min_le_left _ _).trans (min_le_left _ _)
  have hzw : z ≤ w := (min_le_left _ _).trans (min_le_right _ _)
  have hfin : Summable (fun x : T => if S.size x < N then z ^ S.size x else (0:ℝ)) := by
    apply summable_of_ne_finset_zero (s:=S.box N)
    intro x hx
    exact if_neg (fun h => hx (S.mem_box.mpr h.le))
  have hcap : z ≤ 3/5 := min_le_right _ _
  have hgap : z + z^2 < 1 := by nlinarith [mul_nonneg hz₀.le (sub_nonneg.mpr hcap)]
  refine ⟨z,hz,(S.bad_sum hz₀ hgap ?_).1⟩
  apply Summable.of_nonneg_of_le _ _ ((hfreq.add hvisit).add hfin)
  · intro x; split <;> positivity
  intro x
  have hy₀ := hr.trans hy
  have hw₀ := hr.trans hw
  by_cases hb : S.Block x
  · rw [if_pos hb]
    by_cases h₁ : a*S.hits (S.stem 12) x < S.size x
    · rw [if_pos h₁]
      apply le_trans (pow_le_pow_left₀ hz₀.le hzy (S.size x))
      split_ifs <;> linarith [pow_nonneg hw₀.le (S.size x),pow_nonneg hz₀.le (S.size x)]
    rw [if_neg h₁,zero_add]
    by_cases h₂ : S.size x < d * S.delay L 3 x
    · rw [if_pos h₂]
      exact (pow_le_pow_left₀ hz₀.le hzw _).trans (le_add_of_nonneg_right (by split <;> positivity))
    have h₃ : S.size x < N := lt_of_not_ge fun h => hN x h (le_of_not_gt h₁) (le_of_not_gt h₂) hb
    rw [if_neg h₂,zero_add,if_pos h₃]
  rw [if_neg hb]
  split_ifs <;> positivity

/-- Pass to unrooted classes. No law on rooted trees is pushed forward. -/
theorem unrooted_count :
    (∀ n : ℕ, 1 ≤ n → 0 < ((allShapes n).card : ℝ)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ((badShapes n).card : ℝ) ≤ Real.exp (-c*n) * (allShapes n).card := by
  obtain ⟨T,S,h₁,h₂,h₃⟩ := model
  have lower := rooted_le S h₁ h₂ h₃
  have upper := exceptions_le S h₁ h₃
  constructor
  · intro n hn
    have hp : 0 < n * (allShapes n).card := (S.inhabited_level n hn).trans (lower n)
    exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left hp)
  obtain ⟨r,hr,hr',hs,hm,hl⟩ := S.critical
  obtain ⟨z,hz,hb⟩ := bad_roots S hr hr' hs hm
  exact S.exception_rate S.Bad (fun n => (badShapes n).card) (fun n => (allShapes n).card)
    upper lower hr hz hl hb

/-- Two proportions, in the same order as in the article. -/
def ratios (n : ℕ) : ℝ × ℝ :=
  let ordinary := (allTrees n).filter fun G =>
    ∃ f : Equiv.Perm (Fin n), Set.BijOn (lengthOf f) ↑G.edgeFinset (Set.Icc 1 (n-1))
  (((goodShapes n).card : ℝ) / (allShapes n).card,
   ((ordinary.image shape).card : ℝ) / (allShapes n).card)

theorem bounds :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      1 - Real.exp (-c*n) ≤ (ratios n).1 ∧
      (ratios n).1 ≤ (ratios n).2 ∧ (ratios n).2 ≤ 1 := by
  obtain ⟨hp,c,hc,h⟩ := unrooted_count
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 h
  refine ⟨c,hc,max n₀ 1,?_⟩
  intro n hn
  have hpos := hp n ((le_max_right ..).trans hn)
  have he : ((goodShapes n).card:ℝ) + (badShapes n).card = (allShapes n).card := by
    exact_mod_cast RandomTree.Shapes.partition n
  refine ⟨(le_div_iff₀ hpos).mpr ?_,?_,?_⟩
  · have hbad := hn₀ n ((le_max_left ..).trans hn)
    rw [sub_mul,one_mul]
    linarith only [he,hbad]
  · apply div_le_div_of_nonneg_right _ hpos.le
    apply Nat.cast_le.mpr
    apply card_le_card
    apply image_subset_image
    intro G hG
    obtain ⟨ht,hg⟩ := mem_filter.mp hG
    have tree : G.IsTree := (mem_filter.mp ht).2
    obtain ⟨v⟩ := tree.1.nonempty
    obtain ⟨f,_,hf⟩ := hg v
    exact mem_filter.mpr ⟨ht,f,hf⟩
  · exact div_le_one_of_le₀
      (Nat.cast_le.mpr (card_le_card (image_subset_image (filter_subset _ _)))) hpos.le

theorem limits :
    Tendsto (fun n => (ratios n).1) atTop (𝓝 1) ∧
    Tendsto (fun n => (ratios n).2) atTop (𝓝 1) := by
  obtain ⟨c,hc,n₀,h⟩ := bounds
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hc))
  have hv : Tendsto (fun n : ℕ => 1 - Real.exp (-c*n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, neg_mul, sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub he
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hv tendsto_const_nhds ?_ ?_
    · exact (eventually_ge_atTop n₀).mono fun n hn => (h n hn).1
    · exact (eventually_ge_atTop n₀).mono fun n hn => (h n hn).2.1.trans (h n hn).2.2
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hv tendsto_const_nhds ?_ ?_
    · exact (eventually_ge_atTop n₀).mono fun n hn => (h n hn).1.trans (h n hn).2.1
    · exact (eventually_ge_atTop n₀).mono fun n hn => (h n hn).2.2

end Unrooted

/-- The main statement uses only Lean and Mathlib definitions.
The first proportion imposes a prescribed zero at each vertex.
The second is the ordinary proportion of graceful trees. -/
theorem almost_all_trees_up_to_isomorphism :
    let p := fun n : ℕ =>
      let iso : Setoid (SimpleGraph (Fin n)) :=
        { r := fun G H => Nonempty (G ≃g H)
          iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩,
            fun ⟨e⟩ ⟨f⟩ => ⟨RelIso.trans e f⟩⟩ }
      let classOf := Quotient.mk iso
      let length (f : Equiv.Perm (Fin n)) : Sym2 (Fin n) → ℕ :=
        Sym2.lift ⟨fun u v => max (f u).val (f v).val - min (f u).val (f v).val,
          fun u v => by dsimp; rw [max_comm, min_comm]⟩
      let valid (G : SimpleGraph (Fin n)) (f : Equiv.Perm (Fin n)) :=
        Set.BijOn (length f) ↑G.edgeFinset (Set.Icc 1 (n-1))
      let trees := (univ : Finset (SimpleGraph (Fin n))).filter SimpleGraph.IsTree
      let rot := trees.filter fun G => ∀ v, ∃ f : Equiv.Perm (Fin n), (f v).val = 0 ∧ valid G f
      let gr := trees.filter fun G => ∃ f, valid G f
      let total := ((trees.image classOf).card : ℝ)
      (((rot.image classOf).card : ℝ) / total, ((gr.image classOf).card : ℝ) / total)
    (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      1 - Real.exp (-c*n) ≤ (p n).1 ∧ (p n).1 ≤ (p n).2 ∧ (p n).2 ≤ 1) ∧
    Tendsto (fun n => (p n).1) atTop (𝓝 1) ∧
    Tendsto (fun n => (p n).2) atTop (𝓝 1) := by
  intro p
  have hp : p = Unrooted.ratios := by
    funext n
    let length (f : Equiv.Perm (Fin n)) : Sym2 (Fin n) → ℕ :=
      Sym2.lift ⟨fun u v => max (f u).val (f v).val - min (f u).val (f v).val,
        fun u v => by dsimp; rw [max_comm, min_comm]⟩
    have he : length = @RandomTree.lengthOf n := by
      funext f e
      induction e using Sym2.inductionOn with
      | _ u v =>
        change max (f u).val (f v).val - min (f u).val (f v).val =
          ((f u).val - ((f v).val : ℤ)).natAbs
        omega
    let trees := (univ : Finset (SimpleGraph (Fin n))).filter SimpleGraph.IsTree
    let valid (G : SimpleGraph (Fin n)) (f : Equiv.Perm (Fin n)) :=
      Set.BijOn (length f) ↑G.edgeFinset (Set.Icc 1 (n-1))
    let rot := trees.filter fun G => ∀ v, ∃ f : Equiv.Perm (Fin n), (f v).val = 0 ∧ valid G f
    let gr := trees.filter fun G => ∃ f, valid G f
    have hr : rot = (RandomTree.allTrees n).filter RandomTree.Shapes.good := by
      ext G
      simp only [rot,trees,valid,RandomTree.allTrees,mem_filter,RandomTree.Shapes.good,he]
    have hg : gr = (RandomTree.allTrees n).filter (fun G =>
        ∃ f : Equiv.Perm (Fin n), Set.BijOn (RandomTree.lengthOf f) ↑G.edgeFinset (Set.Icc 1 (n-1))) := by
      ext G
      simp only [gr,trees,valid,RandomTree.allTrees,mem_filter,he]
    change (((rot.image RandomTree.Shapes.shape).card:ℝ) / (RandomTree.Shapes.allShapes n).card,
      ((gr.image RandomTree.Shapes.shape).card:ℝ) / (RandomTree.Shapes.allShapes n).card) = _
    rw [hr,hg]
    rfl
  rw [hp]
  obtain ⟨c,hc,n₀,h⟩ := Unrooted.bounds
  exact ⟨⟨c,hc,max 1 n₀,le_max_left _ _,fun n hn =>
    h n ((le_max_right _ _).trans hn)⟩,Unrooted.limits⟩

#check almost_all_trees_up_to_isomorphism
#print axioms almost_all_trees_up_to_isomorphism
