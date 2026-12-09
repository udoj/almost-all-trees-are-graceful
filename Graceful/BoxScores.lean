import Graceful.BoxLoads

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
open Rounding Restricted Filter
abbrev Tests (c : ℕ) := Fin 4 ⊕ Fin c
def scale (m : ℕ) : ℝ := 4*((m+1:ℕ):ℝ)
def pairs (L : ℕ) (A : ℝ) := 4*((L:ℝ)*(2*A)+(L:ℝ)^2*(2*A)^2)
def depth (m j i : ℕ) := min m (j*(i+1))
def need (m L : ℕ) (a ε : ℝ) := Family.loss m L a + 2*ε*scale m

theorem depth_exists {c l : ℕ} (hj : 0 < j) (hc : m ≤ c*j) (hl : j ≤ l) (hm : l ≤ m) :
    ∃ i : Fin c, l ≤ depth m j i.val ∧ depth m j i.val ≤ 2*l := by
  have hp : 0 < c := by
    cases c with
    | zero => simp at hc;omega
    | succ _ => omega
  let i := min (l/j) (c-1)
  refine ⟨⟨i,by unfold i;omega⟩,?_⟩
  change l ≤ min m (j*(i+1)) ∧ min m (j*(i+1)) ≤ 2*l
  have h₁ := Nat.mul_div_le l j
  have h₂ := Nat.mod_add_div l j
  have h₃ := Nat.mod_lt l hj
  have hu := Nat.mul_le_mul_left j (show i ≤ l/j from min_le_left _ _)
  have ha : i = l/j ∨ i+1 = c := by unfold i;omega
  constructor
  · apply le_min hm
    rcases ha with h|h
    · rw [h,Nat.mul_add,Nat.mul_one];omega
    rw [h,Nat.mul_comm];omega
  rw [Nat.mul_add,Nat.mul_one];omega

theorem pair_cost {A a : ℝ} {L : ℕ} (ha : 0 ≤ a) (hd : ((m+1:ℕ):ℝ)*a ≤ A) :
    L*(2*a)+(m+1:ℕ)*((L:ℝ)^2*(2*a)^2) ≤ pairs L A / scale m := by
  have hn : 0 ≤ ((m+1:ℕ):ℝ)*a := by positivity
  rw [le_div_iff₀ (by unfold scale;positivity : 0 < scale m)]
  calc
    _ = pairs L (((m+1:ℕ):ℝ)*a) := by unfold pairs scale;ring
    _ ≤ _ := by
      unfold pairs
      have h₂ := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn)
        (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)) 2
      gcongr

variable {G : SimpleGraph (V m)} {z : V m} {Λ : Layout G z k r s b K t}
    {W : FixedPart Λ n} {I : Type} [Fintype I] {a : ℝ} {L : ℕ}

namespace Family
variable (B : Family W I a L)

def scores (j c : ℕ) : Tests c → B.Row → ℝ
  | .inl i => if i = 0 then fun e => ((B.X e).A.card:ℝ)
    else if i = 1 then fun e => (((B.X e).A ∩ Λ.sites.parents).card:ℝ)
    else if i = 2 then fun e => ((B.X e).dif.card:ℝ)
    else hitsIn B.cat (aboveRange m j \ W.initial.X.dif)
  | .inr i => hitsIn B.cat (window m j (depth m j i.val))

omit [Fintype I] in
theorem size_parts (i) : (B.part i).card ≤ L ∧ (internal G (B.part i)).card ≤ L := by
  have h := B.size i
  rw [slotsOf,card_disjSum] at h
  omega

omit [Fintype I] in
theorem score_range (c j : ℕ) (u : Tests c) (e : B.Row) :
    B.scores j c u e ∈ Set.Icc (0:ℝ) ((L+1:ℕ):ℝ) := by
  have hv : (B.X e).A.card ≤ L := (B.size_parts _).1
  have he : (B.X e).dif.card ≤ L := card_image_le.trans (B.size_parts _).2
  have hp := (card_le_card (inter_subset_left (s₁:=(B.X e).A) (s₂:=Λ.sites.parents))).trans hv
  have hh (D : Finset ℕ) : hitsIn B.cat D e ∈ Set.Icc (0:ℝ) ((L+1:ℕ):ℝ) :=
    ⟨by unfold hitsIn;positivity,Nat.cast_le.mpr ((card_le_card inter_subset_right).trans
      (he.trans (Nat.le_succ _)))⟩
  rcases u with u|u
  · simp only [scores]
    split_ifs
    · exact ⟨by positivity,Nat.cast_le.mpr (hv.trans (Nat.le_succ _))⟩
    · exact ⟨by positivity,Nat.cast_le.mpr (hp.trans (Nat.le_succ _))⟩
    · exact ⟨by positivity,Nat.cast_le.mpr (he.trans (Nat.le_succ _))⟩
    exact hh _
  exact hh _

def vertices := ∑ i, B.weight i * (B.part i).card
def parents := ∑ i, B.weight i * (B.part i ∩ Λ.sites.parents).card
def edges := ∑ i, B.weight i * (internal G (B.part i)).card

theorem totals (ht : ∀ v, B.tickets v ≤ 1) (ha : 0 ≤ a) :
    B.vertices ≤ (∑ e, B.wt e*((B.X e).A.card:ℝ)) + loss m L a ∧
    B.parents ≤ (∑ e, B.wt e*(((B.X e).A ∩ Λ.sites.parents).card:ℝ)) + loss m L a ∧
    B.edges ≤ (∑ e, B.wt e*((B.X e).dif.card:ℝ)) + loss m L a := by
  refine ⟨?_,?_,?_⟩
  · simpa only [vertices,eval,constant] using B.lower (B.total ht) ha
      (fun e => ((B.X e).A.card:ℝ)) (fun i _ => ((B.part i).card:ℝ))
      (fun i _ => Nat.cast_le.mpr (B.size_parts i).1) (fun _ => rfl)
  · simpa only [parents,eval,constant] using B.lower (B.total ht) ha
      (fun e => (((B.X e).A ∩ Λ.sites.parents).card:ℝ))
      (fun i _ => ((B.part i ∩ Λ.sites.parents).card:ℝ))
      (fun i _ => Nat.cast_le.mpr ((card_le_card inter_subset_left).trans (B.size_parts i).1))
      (fun _ => rfl)
  simpa only [edges,eval,constant] using B.lower (B.total ht) ha
    (fun e => ((B.X e).dif.card:ℝ)) (fun i _ => ((internal G (B.part i)).card:ℝ))
    (fun i _ => Nat.cast_le.mpr (B.size_parts i).2)
    (fun e => congrArg Nat.cast (card_image_of_injOn e.property.2.diff).symm)

end Family

end RandomTree.Supply.Box
