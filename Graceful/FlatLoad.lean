import Graceful.FlatCount

noncomputable section
namespace RandomTree.Screen
open Finset Function Slot Placement
open scoped Classical
variable {N K d : ℕ} {ε : ℝ}

theorem raw_flat (K : ℕ) (ε : ℝ) (i : Slot N) :
    raw (flat K ε) i =
      ∑ z : Triple N, flat K ε z * ∑ r, (if entry z r = i then (1:ℝ) else 0) := by
  apply sum_congr rfl
  intro z _
  split
  · rfl
  next hi =>
    have h : ¬good3 K z.2.1 z.1 z.2.2 := fun hh => hi ((cube_iff z).mp hh).1
    simp [flat,h]

theorem raw_flat_max (K : ℕ) (he : 0 < ε) (i : Slot N) :
    raw (flat K ε) i ≤ ∑ z : Triple N, atom N ε *
      ∑ r, (if entry z r = i then (1:ℝ) else 0) := by
  rw [raw_flat]
  exact sum_le_sum (fun z _ => mul_le_mul_of_nonneg_right (flat_le he z)
    (sum_nonneg fun _ _ => by split <;> norm_num))

theorem flat_parent (K : ℕ) (he : 0 < ε) (i : Fin N) :
    raw (flat K ε) (parent i) ≤ ε/2 := by
  refine (raw_flat_max K he (parent i)).trans ?_
  have hn : 0 < N := Nat.zero_lt_of_lt i.isLt
  simp only [Role,Fin.sum_univ_succ]
  simp [Triple,Fintype.sum_prod_type,entry,sum_const,nsmul_eq_mul,sum_ite_irrel,
    mul_ite]
  rw [sum_eq_single i]
  rotate_left
  · intro j _ hj; simp [hj]
  · simp
  simp
  apply le_of_eq
  unfold atom
  field_simp
  ring

theorem flat_position (K : ℕ) (he : 0 < ε) (i : Fin N) :
    raw (flat K ε) (pos i) ≤ ε := by
  refine (raw_flat_max K he (pos i)).trans ?_
  have hn : 0 < N := Nat.zero_lt_of_lt i.isLt
  simp only [Role,Fin.sum_univ_succ]
  simp [Triple,Fintype.sum_prod_type,entry,sum_const,nsmul_eq_mul,sum_ite_irrel,
    mul_add,sum_add_distrib,mul_ite]
  have hh : (∑ j : Fin N, ∑ _ : Fin N, if j = i then atom N ε else 0) = N * atom N ε := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  change (∑ _ : Fin N, ∑ j : Fin N, ∑ _ : Fin N, if j = i then atom N ε else 0)
    + (N:ℝ)*(N*atom N ε) ≤ _
  simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply le_of_eq
  unfold atom
  field_simp
  ring

def flip (N : ℕ) : Equiv.Perm (Triple N) :=
  ⟨fun z => (z.2.2,z.2.1,z.1),fun z => (z.2.2,z.2.1,z.1),fun _ => rfl,fun _ => rfl⟩

def edgeMass (N K : ℕ) (ε : ℝ) (d : ℕ) :=
  ∑ p ∈ pairs N d, ∑ y, flat K ε (p.2,p.1,y)

theorem flat_difference (N K d : ℕ) (ε : ℝ) :
    raw (flat K ε) (diff d : Slot N) = 2*edgeMass N K ε d := by
  let f := fun z : Triple N => if distLabel z.2.1 z.1 = d then flat K ε z else 0
  have hf : ∑ z, f z = edgeMass N K ε d := by
    unfold edgeMass pairs f
    rw [sum_filter]
    simp only [Triple,Fintype.sum_prod_type]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro a _
    by_cases he : distLabel x a = d <;> simp [he]
  rw [raw_flat,← hf,two_mul]
  conv_rhs => rhs; rw [← Equiv.sum_comp (flip N) f]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨a,x,y⟩ _
  simp only [Role,Fin.sum_univ_succ]
  simp [entry,f,flip,flip_dist a x,flat_rev K ε y x a,
    mul_add,mul_ite]

theorem diff_window (he : 0 < ε) (hd : 1 ≤ d) (hk : d ≤ N-1-K) :
    4*((N:ℝ)-d)*((N:ℝ)-(2*K+5))*atom N ε ≤ raw (flat K ε) (diff d : Slot N) ∧
    raw (flat K ε) (diff d : Slot N) ≤ 4*((N:ℝ)-d)*N*atom N ε := by
  rw [flat_difference]
  have hl (p) (h : p ∈ pairs N d) : edgeOK K p.1 p.2 := by
    unfold edgeOK
    rw [(mem_filter.mp h).2]
    exact ⟨hd,hk⟩
  have hu (p : Fin N × Fin N) : ∑ y, flat K ε (p.2,p.1,y) ≤ N*atom N ε := by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s:=univ) fun y _ => flat_le (K:=K) he (p.2,p.1,y)
  have hx := sum_le_sum (s:=pairs N d) fun p h => flat_sum_y he (hl p h)
  have hy := sum_le_sum (s:=pairs N d) (fun p _ => hu p)
  rw [sum_const,nsmul_eq_mul,pairs_size N hd,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_sub (by omega : d ≤ N)] at hx hy
  unfold edgeMass
  constructor <;> linarith only [hx,hy]

end RandomTree.Screen
