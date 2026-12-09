import Graceful.Mixture

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}

def roleCount (A B : Finset (V m)) (c : Hue) := (A.filter fun v => ink B v = c).card
def ratio (m D T r : ℕ) := (r:ℝ)/((plain m D T).card* (D:ℝ))
variable {G : SimpleGraph (V m)} {z : V m} {Λ : Layout G z k r s b K t}
    {W : FixedPart Λ n}
variable {D T M : ℕ} {ε : ℝ}
namespace Pieces
variable (U : Pieces W)

theorem plain_cost (g : Geometry m D (4+28*n) j T) (x : V m) (c : Hue) :
    U.leftSum g (askPos Λ.sites.parents x c) ≤
      ratio m D T (roleCount Λ.forest.A Λ.sites.parents c) := by
  let R := plain m D T
  let f (v : V m) := ink Λ.sites.parents v = c
  have h (v : U.Ordinary) :
      ∑ i : ↥R, 1/(R.card:ℝ) *
        (∑ y ∈ (U.forest.block v).filter f, (forestLaw m D i.val g.width.pos (U.col y)).mass x) ≤
      (((U.forest.block v).filter f).card:ℝ) * (1/((R.card:ℝ)*D)) := by
    rw [← mul_sum,sum_comm]
    have ha := sum_le_sum (s:=(U.forest.block v).filter f)
      fun y _ => forest_label g.width.pos (U.col y) x T
    rw [sum_const,nsmul_eq_mul] at ha
    refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1/(R.card:ℝ))).trans_eq ?_
    ring
  have he := sum_le_sum (s:=univ) fun v _ => h v
  rw [← sum_mul,← Nat.cast_sum,U.forest.count] at he
  refine he.trans_eq ?_
  unfold ratio roleCount
  rw [div_eq_mul_inv,div_eq_mul_inv,one_mul]

theorem plain_empty (g : Geometry m D (4+28*n) j T) (x : V m) (c : Hue)
    (hx : 2*ends x < T) : U.leftSum g (askPos Λ.sites.parents x c) = 0 := by
  apply sum_eq_zero
  intro v _
  apply sum_eq_zero
  intro i _
  apply mul_eq_zero_of_right
  unfold askPos
  apply sum_eq_zero
  intro y _
  by_contra hn
  obtain ⟨_,_,_,_,hl,hu⟩ := forest_support g.width.pos i.property hn
  unfold ends at hx;omega

theorem star_pos (g : Geometry m D (4+28*n) j T) (c : Hue) (x : V m) (p : Law Hue)
    (hs : 0 < Fintype.card (Aux W)) :
    U.rightSum p g (askPos Λ.sites.parents x c) =
      if c = 2 then D/4*starL D (4+28*n) j T g.width U.phase p x else 0 := by
  have he (v : Aux W) :
      ((U.star v).filter (fun y => ink Λ.sites.parents y = c)) =
        if c = 2 then U.star v else ∅ := by
    ext y
    by_cases hy : y ∈ U.star v
    · have hh : ink Λ.sites.parents y = 2 := if_neg (U.no_parent v hy)
      rw [mem_filter,hh]; split <;> simp_all; exact Ne.symm (by assumption)
    split <;> simp [hy]
  by_cases hc : c = 2
  · rw [if_pos hc]
    have h (v : Aux W) (e : StarIx D (4+28*n) j T) :
        askPos Λ.sites.parents x c v.val (U.star v) (U.sun D e.2.val g.width e.1 v) =
        (centerLaw m D (4+28*n) e.2.val g.width U.phase e.1).mass x +
          8*(leafLaw m D e.2.val g.width e.1).mass x := by
      rw [askPos,he v,if_pos hc,star,sum_insert (U.not_tip v)]
      simp only [sun,if_pos rfl]
      congr 1
      have he' (y) (hy : y ∈ U.tips v) : y ≠ v.val := fun h => U.not_tip _ (h ▸ hy)
      rw [sum_congr rfl (fun y hy => congrArg (fun r : Law (V m) => r.mass x)
        (if_neg (he' y hy) : (if y = v.val then centerLaw m D (4+28*n) e.2.val g.width
          U.phase e.1 else leafLaw m D e.2.val g.width e.1) = _)),sum_const,nsmul_eq_mul,U.eight]
      norm_num
    unfold rightSum
    simp_rw [h]
    rw [sum_const,nsmul_eq_mul,card_univ]
    simp only [mul_assoc,← mul_sum,starL]
    have hh : (Fintype.card (Aux W):ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [← mul_assoc, mul_div_cancel₀ _ hh]
  rw [if_neg hc]
  simp only [rightSum,askPos,he,if_neg hc,sum_empty,mul_zero,sum_const_zero]

end Pieces

end RandomTree.Supply.Box
