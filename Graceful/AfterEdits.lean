import Graceful.Scales

noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Slot Colour Filter
open scoped Classical Topology
variable {p : Law Hue} {q γ a ξ σ μ : ℝ} {N J j : ℕ} {y : Draw N → Hue}
    {S D : Finset (Slot N)}

structure Sparse (S D : Finset (Slot N)) (p : Law Hue) (y : Draw N → Hue)
    (q γ ξ : ℝ) : Prop where
  count : S.card ≤ N
  groups : ∀ i, γ*N ≤ (profile (ordinarySlots S) i:ℝ)
  small : (D.card:ℝ) ≤ rate q*N/4
  keep : ∀ (hn : 0 < N) i, available hn y i → i ∉ D → i ∈ S
  positions : ∀ i, y (false,i) = 1 → pos i ∉ D → pos i ∈ S
  positive : ∀ d, diff d ∈ S → 0 < d ∧ d < N
  offset : ∀ d, diff d ∈ S → ξ*N ≤ ((N-d:ℕ):ℝ)
  ends : ∀ d, diff d ∈ S →
    4*((D.filter (atEnd d)).card:ℝ) ≤ (p.mass 1)^2*((N-d:ℕ):ℝ)

theorem Sparse.edits (h : Sparse S D p y q γ ξ) (s : Scale p q γ a ξ μ σ)
    (hl : Large q σ J N) : Edits S D y p q (σ*N) ⌊μ*N⌋₊ := by
  have hn : (0:ℝ) ≤ N := by positivity
  have hm := s.count
  have hf := Nat.floor_le (show 0 ≤ μ*N by positivity)
  refine ⟨?_,h.keep,h.positions,h.positive,?_⟩
  · have hh : (D.card:ℝ)+5*(⌊μ*N⌋₊:ℝ)+3 ≤ allowance q N := by
      linarith only [h.small,hf,mul_le_mul_of_nonneg_right s.total hn,hl.room,floor_rate q N]
    exact_mod_cast hh
  intro d hd
  have hh := mul_le_mul_of_nonneg_left (h.offset d hd) (sq_nonneg (p.mass 1))
  linarith only [h.ends d hd,hh,hf,mul_le_mul_of_nonneg_right s.local_cost hn]

theorem Large.tests (h : Large q σ J N) (hc : S.card ≤ N) (hj : j ≤ J*N) :
    (Fintype.card (Checks S (Fin j)):ℝ)*errorProb N (σ*N) < 1 := by
  have hn := h.hn
  have hh : Fintype.card (Checks S (Fin j)) ≤ (8+2*J)*N := by
    simp only [Checks,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,
      Fintype.card_fin,Fintype.card_bool,Fintype.card_coe]
    rw [add_mul,mul_assoc]
    omega
  have hh' : (Fintype.card (Checks S (Fin j)):ℝ) ≤ (8+2*(J:ℝ))*N := by exact_mod_cast hh
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hh' (by unfold errorProb;positivity)) h.tail

theorem Sparse.setup (h : Sparse S D p y q γ ξ) (ha : Share q γ a)
    (s : Scale p q γ a ξ μ σ) (hl : Large q σ J N) (hj : j ≤ J*N)
    (W : Fin j → Finset (Slot N)) :
    ∃ u : Setup S p y q σ, u.a = a ∧ u.δ = σ*N ∧ u.l = ⌊σ*N⌋₊ ∧
      u.ε = σ/100 ∧ ∀ Q R, u.Thin Q R →
        controlled W (ordinarySlots S) Q R a (σ*N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hl.hn
  have hs := s.pos
  have hp := ha.pos
  have ht := s.rounding ha hl
  have h₁ : ((ordinarySlots S).card:ℝ) ≤ N := by
    exact_mod_cast (card_le_card (filter_subset eligible S)).trans h.count
  have h₂ : γ*N ≤ (S.card:ℝ) := by
    apply (h.groups 0).trans
    exact_mod_cast card_le_card ((filter_subset _ _).trans (filter_subset _ _))
  have hu : 4805*(4*a*(ordinarySlots S).card+6*(σ*N)) ≤ 48050*a*N := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hp.le,mul_le_mul_of_nonneg_right s.size hn.le]
  have h₃ : ∀ i, 3*(σ*N)+4*(⌊σ*N⌋₊:ℝ)+1 ≤ (profile (ordinarySlots S) i:ℝ)*a := by
    intro i
    linarith only [Nat.floor_le (show 0 ≤ σ*N by positivity),hl.floor,
      mul_le_mul_of_nonneg_right (h.groups i) hp.le,mul_le_mul_of_nonneg_right s.groups hn.le]
  have h₄ : (D.card:ℝ)+4805*(4*a*(ordinarySlots S).card+6*(σ*N)) ≤ (allowance q N:ℝ) := by
    linarith only [hu,h.small,mul_le_mul_of_nonneg_right ha.budget hn.le,hl.room,floor_rate q N]
  have h₅ := lt_of_le_of_lt hu ((mul_lt_mul_of_pos_right ha.small hn).trans_le h₂)
  exact ⟨⟨D,⌊μ*N⌋₊,⌊σ*N⌋₊,a,σ*N,σ/100,j,W,h.edits s hl,h.count,ha.pos,ha.bound,
    mul_pos hs hn,h₃,ht.1,ht.2,hl.tests h.count hj,h₄,h₅⟩,rfl,rfl,rfl,rfl,fun _ _ ht' => ht'.2.2.2.2⟩

end RandomTree.Reserve
