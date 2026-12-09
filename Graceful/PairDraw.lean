import Graceful.FreePairs
import Graceful.GoodDraw

noncomputable section
namespace RandomTree.Prune.Periodic
open Finset Function SimpleGraph Placement Colour Slot Real Filter
open scoped Classical Topology
variable {N n k : ℕ} {p : Bool} {z : Fin N} {G : SimpleGraph (Fin N)}
    {H : Start G z} {Q : Finset (Fin N)} {x : Draw N → Hue} {δ : ℝ}

def Pairs.test (V : Pairs N p k) : Test (Draw N) Hue (Fin (k/840)) where
  slots i := {(false,V.x i),(false,V.u i)}
  want _ _ := 1
  weight _ := 1

theorem Pairs.exposure_le (V : Pairs N p k) (v : Draw N) : exposure V.test v ≤ 2 := by
  let a := fun i => (false,V.x i)
  let b := fun i => (false,V.u i)
  have ha : Injective a := fun _ _ he => V.hx (congrArg Prod.snd he)
  have hb : Injective b := fun _ _ he => V.hu (congrArg Prod.snd he)
  simp only [test,exposure,abs_one,sum_boole]
  have ht : (univ.filter fun i => v ∈ ({a i,b i} : Finset (Draw N))).card ≤ 2 := by
    apply le_trans _ ((card_union_le _ _).trans (Nat.add_le_add
      (Reserve.at_most_one ha v) (Reserve.at_most_one hb v)))
    apply card_le_card
    intro i hi
    simpa [eq_comm] using hi
  exact_mod_cast ht

theorem Pairs.mean (V : Pairs N p k) (P : Law Hue) :
    (P.mass 1)^2*((k/840:ℕ):ℝ) ≤ forecast (fun _ => P) V.test := by
  have hp : P.mass 1 ≤ 1 := (single_le_sum (f:=P.mass) (fun i _ => P.pos i)
    (mem_univ 1)).trans P.total.le
  rw [show (P.mass 1)^2*((k/840:ℕ):ℝ) = ∑ _ : Fin (k/840), (P.mass 1)^2 by simp [mul_comm]]
  apply sum_le_sum
  intro i _
  simp only [test,one_mul,prod_const]
  exact pow_le_pow_of_le_one (P.pos 1) hp ((card_insert_le _ _).trans (by simp))

def Spares (P : Law Hue) (δ : ℝ) (p : Bool) (k : ℕ) (x : Draw N → Hue) :=
  ∀ B : Finset (Slot N), 2*(B.card:ℝ)+δ ≤ (P.mass 1)^2*((k/840:ℕ):ℝ) →
    ∃ a b : Fin N, FreeAt p false k a ∧ FreeAt p true k b ∧ distLabel a b = N-1-k ∧
      x (false,a) = 1 ∧ x (false,b) = 1 ∧ pos a ∉ B ∧ pos b ∉ B

theorem Pairs.survive (V : Pairs N p k) (P : Law Hue)
    (ha : |Colour.score V.test x - forecast (fun _ => P) V.test| < δ) :
    Spares P δ p k x := by
  intro B hB
  let a := fun i => pos (V.x i)
  let b := fun i => pos (V.u i)
  have hi : Injective a := fun _ _ he => V.hx (Slot.pos.inj he)
  have hj : Injective b := fun _ _ he => V.hu (Slot.pos.inj he)
  let S := univ.filter fun i => a i ∈ B ∨ b i ∈ B
  have hs : S.card ≤ 2*B.card := Reserve.avoid_two a b hi hj B
  by_contra hh
  have he : Colour.score V.test x ≤ (S.card:ℝ) := by
    rw [show (S.card:ℝ) = ∑ i : Fin (k/840), if i ∈ S then (1:ℝ) else 0 by simp]
    apply sum_le_sum
    intro i _
    simp only [test,hit,one_mul]
    split
    next ht =>
      have hv : i ∈ S := by
        by_contra h'
        apply hh
        exact ⟨V.x i,V.u i,V.left i,V.right i,V.gap i,ht _ (mem_insert_self _ _),
          ht _ (mem_insert_of_mem (mem_singleton_self _)),
          not_or.mp fun hx => h' (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩
      simp [hv]
    split <;> norm_num
  have hu : (S.card:ℝ) ≤ 2*B.card := by exact_mod_cast hs
  linarith only [hu,he,V.mean P,(abs_lt.mp ha).1,hB]

def SpareDraw (P : Law Hue) (δ : ℝ) (x : Draw N → Hue) :=
  ∀ p k, 2000 ≤ k → 10*k ≤ N-1 → Spares P δ p k x

theorem spare_failure (P : Law Hue) (hN : 0 < N) (hd : 0 < δ) :
    prob (product fun _ : Draw N => P) (fun x => ¬ SpareDraw P δ x) ≤
      2*N*2*exp (-(δ^2)/(16*N)) := by
  let R := product fun _ : Draw N => P
  let bad := fun (j : Bool × Fin N) (x : Draw N → Hue) =>
    2000 ≤ j.2.val ∧ 10*j.2.val ≤ N-1 ∧ ¬ Spares P δ j.1 j.2.val x
  have hb (j : Bool × Fin N) : prob R (bad j) ≤ 2*exp (-(δ^2)/(16*N)) := by
    by_cases h : 2000 ≤ j.2.val ∧ 10*j.2.val ≤ N-1
    · obtain ⟨V⟩ := progression j.1 h.1 h.2
      have hn : (0:ℝ) < N := by exact_mod_cast hN
      have h₁ : (Fintype.card (Draw N):ℝ) ≤ 2*N := by simp [Draw]
      have h₂ (_ : Unit) (i : Draw N) : exposure V.test i ≤ (2*(2*N:ℝ))/(2*N) := by
        rw [mul_div_cancel_right₀ _ (by positivity)]
        exact V.exposure_le i
      have ht := Restricted.failure_tests (fun _ => P) (fun _ : Unit => V.test)
        (by positivity) h₁ (by positivity) h₂ hd
      have he : -(δ^2)*(2*N)/(2*(2*(2*N))^2) = -(δ^2)/(16*N) := by field_simp;ring
      rw [he,Fintype.card_unit,Nat.cast_one,one_mul] at ht
      refine le_trans ?_ ht
      unfold prob
      apply mono
      intro y
      split
      next hh =>
        have hu : ¬ Accurate (fun _ => P) (fun _ : Unit => V.test) (fun _ => δ) y :=
          fun h' => hh.2.2 (V.survive P (h' ()))
        rw [if_pos hu]
      split <;> norm_num
    have hz (x) : ¬ bad j x := fun hv => h ⟨hv.1,hv.2.1⟩
    simp only [prob,hz,if_false,constant]
    positivity
  apply (union_bound R _ bad (by
    intro y hy
    unfold SpareDraw at hy
    push_neg at hy
    obtain ⟨p,k,hk,hm,h⟩ := hy
    exact ⟨(p,⟨k,by omega⟩),hk,hm,h⟩)).trans
  apply (sum_le_sum (fun j _ => hb j)).trans
  simp [mul_assoc]

theorem spare_limit (P : Law Hue) (hd : 0 < δ) :
    Tendsto (fun n => prob (product fun _ : Draw n => P) (fun x => ¬ SpareDraw P (δ*n) x))
      atTop (𝓝 0) := by
  have hu := (Reserve.exp_decay hd).const_mul 2
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) hu
  · filter_upwards with n
    unfold prob Colour.mean
    apply sum_nonneg
    intro y _
    exact mul_nonneg (Law.pos _ _) (by dsimp only;split <;> norm_num)
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [mul_assoc] using spare_failure P hn (mul_pos hd (show (0:ℝ) < n by exact_mod_cast hn))

end RandomTree.Prune.Periodic
