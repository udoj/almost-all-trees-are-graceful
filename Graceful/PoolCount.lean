import Graceful.PoolPaths

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

variable {d i : ℕ} {b : Bool} {x : Label m}

theorem arms_spec (hm : 100000 ≤ m) (h : i ∈ arms U b x) :
    site b (move x i) ∈ U ∧ diff i ∈ U ∧ distLabel x (move x i) = i ∧ small m i := by
  obtain ⟨hi,hf⟩ := mem_filter.mp h
  have ht := moved hi x
  obtain ⟨h1,h2⟩ := mem_Ico.mp hi
  have hp : 1 ≤ i := by omega
  exact ⟨hf (by simp [arm]),hf (by simp [arm]),ht,hp,by omega⟩

theorem pair_count {A : Type} (F : Finset A) (S : Finset ℕ) (T : ℕ → Finset ℕ)
    (x y : A → ℕ) {a b : ℝ} (ha : a ≤ S.card) (hb : 0 ≤ b)
    (ht : ∀ i ∈ S, b ≤ (T i).card)
    (fin : ∀ i ∈ S, ∀ j ∈ T i, ∃ e ∈ F, x e = i ∧ y e = j) :
    a*b ≤ (F.card:ℝ) := by
  have h : S.sigma T ⊆ F.image (fun e => (⟨x e,y e⟩ : Σ _ : ℕ, ℕ)) := by
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_sigma.mp hij
    obtain ⟨e,he,hx,hy⟩ := fin i hi j hj
    exact mem_image.mpr ⟨e,he,by rw [hx,hy]⟩
  have hc : ((S.sigma T).card:ℝ) ≤ F.card := by
    exact_mod_cast ((card_le_card h).trans card_image_le)
  refine le_trans (mul_le_mul_of_nonneg_right ha hb) (le_trans ?_ hc)
  rw [card_sigma,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum ht

def density (q : ℝ) := q^4/10000

variable (a : Size m K q ξ p) (ha : ManyArms U q)
include a ha

theorem Size.remaining (b : Bool) (x : Label m) (d : ℕ) :
    q^2*m/100 ≤ ((arms U b x).erase d).card := by
  have hs : ((arms U b x).card:ℝ) ≤ ((arms U b x).erase d).card + (1:ℝ) := by
    exact_mod_cast (show (arms U b x).card ≤ ((arms U b x).erase d).card+1 from
      by rw [card_erase_eq_ite];split <;> omega)
  have hh := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one a.positive.le a.qle (by decide : 2 ≤ 5)) a.mpos.le
  linarith only [a.large,ha b x,hs,hh]

theorem Size.byLabel (u : ↥U) (b : Bool) (x : Label m) (hu : u.val = site b x) :
    density q*m*m ≤ ((family U u).card:ℝ) := by
  let X := fun i => if b then x else move x i
  let A := fun i => if b then move x i else x
  let T := fun i => (arms U true (X i)).erase i
  have hq := a.positive
  have hU : site b x ∈ U := hu ▸ u.property
  have hp := pair_count (family U u) (arms U (!b) x) T
    (fun e => distLabel e.val.1 e.val.2.1) (fun e => distLabel e.val.2.1 e.val.2.2)
    (ha (!b) x) (b:=q^2*m/100) (by positivity) (fun i _ => a.remaining ha true (X i) i)
  have h : q^2*m/50*(q^2*m/100) ≤ ((family U u).card:ℝ) := by
    apply hp
    intro i hi j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    obtain ⟨hiU,hdi,hei,hsi⟩ := arms_spec a.N hi
    obtain ⟨hyU,hdj,hej,hsj⟩ := arms_spec a.N hj'
    have hx : parent (A i) ∈ U ∧ pos (X i) ∈ U ∧ distLabel (A i) (X i) = i := by
      cases b
      · exact ⟨hU,hiU,hei⟩
      exact ⟨hiU,hU,(dist_symm _ _).trans hei⟩
    obtain ⟨e,he⟩ := make_path hx.1 hx.2.1 (y:=move (X i) j) hyU
      (by rw [hx.2.2];exact hdi) (by rw [hej];exact hdj)
      (by rw [hej];exact hsj.1) (by rw [hx.2.2,hej];exact Ne.symm hne)
    refine ⟨e,mem_filter.mpr ⟨mem_univ _,?_⟩,by dsimp only;rw [he];exact hx.2.2,by dsimp only;rw [he];exact hej⟩
    have hs : short (A i,X i,move (X i) j) := by
      simp only [short,hx.2.2,hej]; exact ⟨hsi,hsj⟩
    rw [he,hu]
    cases b <;> exact ⟨rfl,hs⟩
  unfold density
  linarith only [h,show 0 ≤ q^4*m^2 by positivity]

end RandomTree.Supply
