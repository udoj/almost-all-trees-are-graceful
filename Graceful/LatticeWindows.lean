import Graceful.BoxLimit

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}

variable {D M w a l x : ℕ} {S : Finset ℕ}

def coversAt (w l a x i : ℕ) := w*i+a ≤ x ∧ x < w*i+a+l*w
def multiplicity (S : Finset ℕ) (w l a x : ℕ) := ∑ i ∈ S, mark (coversAt w l a x i)

theorem coversAt_iff (hw : 0 < w) (i : ℕ) :
    coversAt w l a x i ↔ a ≤ x ∧ i ≤ (x-a)/w ∧ (x-a)/w < i+l := by
  rw [Nat.le_div_iff_mul_le hw,Nat.div_lt_iff_lt_mul hw,Nat.add_mul,Nat.mul_comm i]
  unfold coversAt
  omega

theorem mult_upper (hw : 0 < w) (S : Finset ℕ) (l a x) :
    multiplicity S w l a x ≤ l := by
  let v := (x-a)/w
  have hs : S.filter (coversAt w l a x) ⊆ Ico (v+1-l) (v+1) := by
    intro i hi
    rw [mem_filter,coversAt_iff hw] at hi
    rw [mem_Ico];unfold v;omega
  have hh := card_le_card hs
  rw [Nat.card_Ico] at hh
  unfold multiplicity mark
  rw [sum_boole,Nat.cast_le]
  exact hh.trans (by omega)

theorem mult_eq (hw : 0 < w) (hx : a+l*w ≤ x)
    (h : ∀ i, coversAt w l a x i → i ∈ S) :
    multiplicity S w l a x = l := by
  let v := (x-a)/w
  have hs : S.filter (coversAt w l a x) = Ico (v+1-l) (v+1) := by
    ext i
    rw [mem_filter,and_iff_right_of_imp (h i),coversAt_iff hw,mem_Ico]
    unfold v;omega
  have hv : l ≤ v := (Nat.le_div_iff_mul_le hw).mpr (by omega)
  unfold multiplicity mark
  rw [sum_boole,hs,Nat.card_Ico,show v+1-(v+1-l)=l by omega]

def avgOff (A : Finset ℕ) (f : ℕ → ℝ) := (∑ u ∈ A, f u)/(A.card:ℝ)

theorem avgOff_mono {A : Finset ℕ} {f g : ℕ → ℝ} (h : ∀ i ∈ A, f i ≤ g i) :
    avgOff A f ≤ avgOff A g := div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem avgOff_const {A : Finset ℕ} (h : A.Nonempty) (c : ℝ) :
    avgOff A (fun _ => c) = c := by
  have hc : (A.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  rw [avgOff,sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ hc]

theorem avgOff_sum (S A : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ S, avgOff A (f i) = avgOff A (fun a => ∑ i ∈ S, f i a) := by
  simp only [avgOff,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

def strip (A : Finset ℕ) (w l x i : ℕ) :=
  avgOff A (fun a => mark (coversAt w l a x i)) / ((l*w:ℕ):ℝ)

theorem strip_sum (A : Finset ℕ) (S : Finset ℕ) (w l x : ℕ) :
    ∑ i ∈ S, strip A w l x i =
      avgOff A (fun a => multiplicity S w l a x) / ((l*w:ℕ):ℝ) := by
  simp only [strip,div_eq_mul_inv,← sum_mul,avgOff_sum,multiplicity]

theorem strip_upper {A : Finset ℕ} (ha : A.Nonempty) (hw : 0 < w) (hl : 0 < l)
    (S : Finset ℕ) (x) : ∑ i ∈ S, strip A w l x i ≤ 1/(w:ℝ) := by
  rw [strip_sum]
  have ht := avgOff_mono (A:=A) (fun a _ => mult_upper hw S l a x)
  rw [avgOff_const ha] at ht
  refine (div_le_div_of_nonneg_right ht (Nat.cast_nonneg (l*w))).trans_eq ?_
  push_cast;field_simp

theorem strip_exact {A : Finset ℕ} (ha : A.Nonempty) (hw : 0 < w) (hl : 0 < l)
    (hx : ∀ a ∈ A, a+l*w ≤ x) (h : ∀ a ∈ A, ∀ i, coversAt w l a x i → i ∈ S) :
    ∑ i ∈ S, strip A w l x i = 1/(w:ℝ) := by
  have he : avgOff A (fun a => multiplicity S w l a x) = l := by
    refine Eq.trans ?_ (avgOff_const ha (l:ℝ))
    exact congrArg (fun u : ℝ => u/(A.card:ℝ))
      (sum_congr rfl (fun a ha => mult_eq hw (hx a ha) (h a ha)))
  rw [strip_sum,he];push_cast;field_simp

end RandomTree.Supply.Box
