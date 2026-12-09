import Graceful.Mixture

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}

variable {D T h : ℕ}
theorem plain_positive (g : Geometry m D h j T) : 0 < (plain m D T).card := by
  have := (plain_size (m:=m) (T:=T) g.width.pos).2
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,mul_zero] at this
  have ht := g.size
  have := g.cut
  have := g.sep
  have := g.thin
  omega
variable {G : SimpleGraph (V m)} {z : V m} {Λ : Layout G z k r s b K t}
    {W : FixedPart Λ n}
variable {D T M : ℕ} {ε : ℝ}
namespace Pieces
variable (U : Pieces W)

theorem left_value (g : Geometry m D (4+28*n) j T) (f : V m → Finset (V m) → ℝ) :
    U.leftSum g (fun v A _ => f v A) = ∑ i : U.Ordinary, f i.val (U.forest.block i) := by
  have hv : (0:ℝ) < (plain m D T).card := by exact_mod_cast plain_positive g
  apply sum_congr rfl
  intro v _
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  field_simp

theorem lower_mass (p : Law Hue) (g : Geometry m D (4+28*n) j T)
    (f : Finset (V m) → ℕ) :
    ∑ i : U.Ordinary, (f (U.forest.block i):ℝ) ≤ U.level p g (askSize f) := by
  rw [decomp];unfold askSize;rw [U.left_value g (fun _ A => (f A:ℝ))]
  apply le_add_of_nonneg_right
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (by positivity) (factor_range _ _ _).1) (by positivity)

theorem level_counts (p : Law Hue) (g : Geometry m D (4+28*n) j T) :
    (Λ.forest.A.card:ℝ) ≤ U.level p g (askSize Finset.card) ∧
    ((Λ.forest.A ∩ Λ.sites.parents).card:ℝ) ≤ U.level p g
      (askSize fun A => (A ∩ Λ.sites.parents).card) ∧
    ((internal G Λ.forest.A).card:ℝ) ≤ U.level p g
      (askSize fun A => (internal G A).card) := by
  have hh := U.forest.count (fun _ => True)
  simp at hh
  have hv := U.forest.count (fun i => i ∈ Λ.sites.parents)
  simp only [filter_mem_eq_inter] at hv
  refine ⟨?_,?_,?_⟩
  · rw [← hh,Nat.cast_sum];exact U.lower_mass p g Finset.card
  · rw [← hv,Nat.cast_sum];exact U.lower_mass p g (fun A => (A ∩ Λ.sites.parents).card)
  rw [← U.forest.edge_count,Nat.cast_sum];exact U.lower_mass p g (fun A => (internal G A).card)

theorem right_token (p : Law Hue) (g : Geometry m D (4+28*n) j T) (hT : T ≤ Fintype.card (Aux W))
    (x : V m) : U.rightSum p g (askToken x) ≤ ∑ i : Aux W, mark (i.val = x) := by
  have hd := g.width.pos
  have ht := g.cut
  have := g.sep
  have hp : (0:ℝ) < Fintype.card (Aux W) := by exact_mod_cast (show 0 < Fintype.card (Aux W) by omega)
  have hv : D * Fintype.card (StarIx D (4+28*n) j T) ≤ 2*T := by
    simp only [StarIx,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
    have hu : D*(grid D (4+28*n) j T).card ≤ T :=
      (Nat.mul_le_mul_left D ((card_filter_le _ _).trans (card_range _).le)).trans (Nat.mul_div_le _ _)
    rw [mul_left_comm];omega
  have ha : (Fintype.card (StarIx D (4+28*n) j T):ℝ) *
      (D/4/(Fintype.card (Aux W):ℝ)) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [show (D:ℝ)*Fintype.card (StarIx D (4+28*n) j T) ≤ 2*T by exact_mod_cast hv,
      Nat.cast_le (α:=ℝ) |>.mpr hT,Nat.cast_nonneg (α:=ℝ) T]
  apply sum_le_sum
  intro i _
  unfold askToken
  rw [← sum_mul]
  apply mul_le_of_le_one_left (mark_nn _)
  have hb := sum_le_sum (s:=univ) (fun e (_ : e ∈ (univ : Finset (StarIx D (4+28*n) j T))) =>
    mul_le_of_le_one_right (by positivity : 0 ≤ (D:ℝ)/4/Fintype.card (Aux W))
      (factor_range p j (4*(D*e.2.val))).2)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using hb.trans (by
    rw [sum_const,card_univ,nsmul_eq_mul];exact ha)

theorem level_token (p : Law Hue) (g : Geometry m D (4+28*n) j T) (hT : T ≤ Fintype.card (Aux W))
    (x : V m) : U.level p g (askToken x) ≤ 1 := by
  have h := U.right_token p g hT x
  rw [decomp];unfold askToken;rw [U.left_value g (fun v _ => mark (v = x))]
  refine (add_le_add le_rfl h).trans ?_
  have he : ∑ i : U.Tok, mark (U.token i = x) ≤ 1 := by
    by_cases hx : ∃ i, U.token i = x
    · obtain ⟨i,rfl⟩ := hx
      rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => no (fun he => hj (U.token_inj he)))]
      exact mark_le _
    push_neg at hx
    rw [sum_eq_zero fun i _ => no (hx i)];norm_num
  rw [Fintype.sum_sum_type] at he
  exact he

end Pieces

end RandomTree.Supply.Box
