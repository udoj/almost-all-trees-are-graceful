import Graceful.Mixture

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}

theorem sum_edges {G : SimpleGraph (V m)} {S : Finset (V m)}
    (z : V m) (P : V m → Law (V m)) (d) (x : ℝ)
    (h : ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → duo (P v) (P w) d = x) :
    askDiff G d z S P = (internal G S).card * x := by
  unfold askDiff countAt
  rw [expect_sum]
  have hh (e) (he : e ∈ internal G S) :
      mean (product P) (fun f => mark (partialLength f e = d)) = x := by
    induction e using Sym2.inductionOn with
    | _ v w =>
      obtain ⟨hv,hw,ha⟩ := edge_ends (G:=G) (S:=S) (inr_mem_disjSum.mpr he)
      rw [edge_prob _ ha.ne,h _ hv _ hw ha]
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]

variable {G : SimpleGraph (V m)} {z : V m} {Λ : Layout G z k r s b K t}
    {W : FixedPart Λ n}
variable {D T M : ℕ} {ε : ℝ}
namespace Pieces
variable (U : Pieces W)

theorem left_edges (g : Geometry m D (4+28*n) j T) (d : ℕ) :
    U.leftSum g (askDiff G d) =
      ((internal G Λ.forest.A).card:ℝ)/(plain m D T).card * forestD m D T d g.width.pos := by
  have hh (v : U.Ordinary) (i : ↥(plain m D T)) :
      askDiff G d v.val (U.forest.block v) (fun x => forestLaw m D i.val g.width.pos (U.col x)) =
      (internal G (U.forest.block v)).card *
        duo (forestLaw m D i.val g.width.pos false) (forestLaw m D i.val g.width.pos true) d := by
    apply sum_edges
    intro x _ y _ ha
    have hn := U.alt x y ha
    cases hx : U.col x <;> simp [hx] at hn <;> rw [hn]
    exact duo_comm _ _ _
  unfold leftSum
  simp_rw [hh]
  rw [← U.forest.edge_count,Nat.cast_sum]
  simp only [← mul_sum]
  have he : (∑ i : ↥(plain m D T), duo (forestLaw m D i.val g.width.pos false)
      (forestLaw m D i.val g.width.pos true) d) = forestD m D T d g.width.pos := by
    rw [← attach_eq_univ,sum_attach _ (fun i => duo (forestLaw m D i g.width.pos false)
      (forestLaw m D i g.width.pos true) d)];rfl
  rw [he,← sum_mul]
  ring

theorem right_edges (g : Geometry m D (4+28*n) j T) (d : ℕ) (p : Law Hue)
    (hs : 0 < Fintype.card (Aux W)) :
    U.rightSum p g (askDiff G d) =
      2*D*∑ s, starD m D (4+28*n) j T d g.width U.phase s p := by
  let f (e : StarIx D (4+28*n) j T) :=
    duo (centerLaw m D (4+28*n) e.2.val g.width U.phase e.1) (leafLaw m D e.2.val g.width e.1) d
  have hh (v : Aux W) (e : StarIx D (4+28*n) j T) :
      askDiff G d v.val (U.star v) (U.sun D e.2.val g.width e.1 v) = 8*f e := by
    rw [show (8:ℝ) = ((internal G (U.star v)).card:ℝ) by rw [U.star_edges];norm_num]
    apply sum_edges
    intro x hx y hy ha
    rcases U.inner _ hx hy ha with ⟨he,he'⟩|⟨he,he'⟩
    · have hn : y ≠ v.val := fun h => U.not_tip v (h ▸ he')
      simp [sun,he,hn,f]
    have hn : x ≠ v.val := fun h => U.not_tip v (h ▸ he')
    rw [duo_comm]
    simp [sun,he,hn,f]
  have he : (∑ e : StarIx D (4+28*n) j T, factorAt p j (4*(D*e.2.val))*f e) =
      ∑ s, starD m D (4+28*n) j T d g.width U.phase s p := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro s _
    rw [← attach_eq_univ]
    exact sum_attach _ (fun i => factorAt p j (4*(D*i))*duo
      (centerLaw m D (4+28*n) i g.width U.phase s) (leafLaw m D i g.width s) d)
  unfold rightSum
  simp_rw [hh]
  rw [sum_const,nsmul_eq_mul,card_univ,← he,mul_sum,mul_sum]
  apply sum_congr rfl
  intro e _
  have hp : (Fintype.card (Aux W):ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [Aux,Fintype.card_coe] at hp ⊢
  field_simp;ring

end Pieces

end RandomTree.Supply.Box
