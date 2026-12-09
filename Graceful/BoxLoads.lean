import Graceful.BoxPairs

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
open Rounding Restricted

def countAt {E X : Type} (T : Finset E) (f : E → X) (x : X) :=
  ∑ v ∈ T, mark (f v = x)

theorem count_ge {E X : Type} (T : Finset E) (f : E → X) (x : X) {i} (hi : i ∈ T)
    (he : f i = x) : 1 ≤ countAt T f x :=
  mark_sum _ _ (fun _ _ => mark_nn _) ⟨i,hi,(yes he).ge⟩

theorem count_total {E X : Type} [DecidableEq X] (T : Finset E) (f : E → X) (s : Finset X) :
    ∑ x ∈ s, countAt T f x = ((T.filter fun v => f v ∈ s).card:ℝ) := by
  unfold countAt
  rw [sum_comm,← sum_boole]
  simp [mark,eq_comm]

theorem count_image {E X : Type} [DecidableEq X] (T : Finset E) (f : E → X) (s : Finset X)
    (h : Set.InjOn f ↑T) :
    ∑ x ∈ s, countAt T f x = ((s ∩ T.image f).card:ℝ) := by
  rw [count_total,← card_image_of_injOn (f:=f) (h.mono (show
    (↑(T.filter fun v => f v ∈ s) : Set E) ⊆ ↑T from fun _ hi => (mem_filter.mp hi).1))]
  congr 2
  ext x
  simp only [mem_image,mem_filter,mem_inter]
  constructor
  · rintro ⟨i,⟨hi,hx⟩,rfl⟩;exact ⟨hx,i,hi,rfl⟩
  rintro ⟨hx,i,hi,rfl⟩;exact ⟨i,⟨hi,hx⟩,rfl⟩

theorem marginal (P : V m → Law (V m)) (v x : V m) :
    mean (product P) (fun f => mark (f v = x)) = (P v).mass x := by
  rw [← resample P v]
  simp [mark,mean,mul_ite,← sum_mul,Law.total]

variable {G : SimpleGraph (V m)} {z : V m} {Λ : Layout G z k r s b K t}
    {W : FixedPart Λ n} {I : Type} [Fintype I] {a : ℝ} {L : ℕ}

namespace Family
variable (B : Family W I a L)

def atLabel (x : V m) (c : Hue) :=
  ∑ i, B.weight i * ∑ v ∈ (B.part i).filter (fun v => ink Λ.sites.parents v = c),
    (B.P i v).mass x

def atDiff (d : ℕ) := B.eval fun i f => countAt (internal G (B.part i)) (partialLength f) d

theorem labels (x : V m) (c : Hue) :
    request B.cat.use B.cat.want B.wt (.inr (false,x)) c ≤ B.atLabel x c := by
  let T i := (B.part i).filter (fun v => ink Λ.sites.parents v = c)
  let f i g := countAt (T i) g x
  have he : B.atLabel x c = B.eval f := by simp only [atLabel,eval,f,countAt,T,expect_sum,marginal]
  rw [he]
  let u (e : B.Row) := mark (Sum.inr (false,x) ∈ B.use e ∧ B.ask e (.inr (false,x)) = c)
  have hh : request B.cat.use B.cat.want B.wt (.inr (false,x)) c = ∑ e, B.wt e*u e := by
    unfold request
    apply sum_congr rfl
    intro e _
    change (if Sum.inr (false,x) ∈ B.use e ∧ B.ask e (.inr (false,x)) = c then _ else _) = _
    unfold u mark
    split <;> simp_all only [if_true,if_false,mul_zero,mul_one]
  rw [hh]
  have hn (i) (g) : 0 ≤ f i g := sum_nonneg fun _ _ => mark_nn _
  apply B.upper _ f hn
  intro e
  unfold u mark
  split
  next h =>
    obtain ⟨u,hu,he'⟩ := (B.uses _ _).mp h.1
    rcases u with v|l
    · have hv := inl_mem_disjSum.mp hu
      have hvx : e.val.2 v = x := congrArg Prod.snd he'
      have hc := (B.typeAt e v hv).symm
      rw [hvx,h.2] at hc
      exact count_ge _ _ _ (mem_filter.mpr ⟨hv,hc⟩) hvx
    simp [key] at he'
  exact hn _ _

theorem differences (x : V m) : Rounding.load B.cat.use B.wt (.inr (true,x)) ≤ B.atDiff x.val := by
  refine B.upper _ _ (fun _ _ => sum_nonneg fun _ _ => mark_nn _) ?_
  intro e
  change inc B.use (.inr (true,x)) e ≤ countAt (internal G (B.part e.val.1)) (partialLength e.val.2) x.val
  unfold inc
  split
  next h =>
    obtain ⟨u,hu,he⟩ := (B.uses _ _).mp h
    rcases u with v|l
    · simp [key] at he
    exact count_ge _ _ _ (inr_mem_disjSum.mp hu) ((key_num e.val.2 (.inr l)).symm.trans
      (congrArg (fun z : Index m => z.2.val) he))
  exact sum_nonneg fun _ _ => mark_nn _

theorem boundaries (ht : ∀ v, B.tickets v ≤ 1) (ha : 0 ≤ a) (D : Finset ℕ) :
    ∑ d ∈ D, B.atDiff d ≤ (∑ e, B.wt e * hitsIn B.cat D e) + loss m L a := by
  unfold atDiff
  rw [← B.eval_sum D (fun d i f => countAt (internal G (B.part i)) (partialLength f) d)]
  apply B.lower (B.total ht) ha
  · intro i f
    rw [count_total,Nat.cast_le]
    exact (card_filter_le _ _).trans ((show (internal G (B.part i)).card ≤
      (slotsOf G (B.part i)).card by simp [slotsOf]).trans (B.size i))
  intro e
  exact count_image _ _ D e.property.2.diff

end Family

end RandomTree.Supply.Box
