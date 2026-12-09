import Graceful.Ends

noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Slot Colour Real Filter
open scoped Classical Topology
variable {N M : ℕ} {p : Law Hue} {q δ : ℝ} {y : Draw N → Hue} {hn : 0 < N}
    {S D : Finset (Slot N)}

def route : (Bool × Fin N) ⊕ Fin N → Task N
  | .inl (b,a) => fixedSlot (point b a)
  | .inr a => firstEdge a

def routes (q : ℝ) (y : Draw N → Hue) :=
  ∀ hn, ∀ i, Enough hn (route i) (allowance q N) y

theorem routes_bound (hq : 0 < q) (hp : ∀ i, q ≤ p.mass i) (hN : 1000 ≤ N) :
    prob (product fun _ : Draw N => p) (fun y => ¬ routes q y) ≤
      8*(N:ℝ)*N*2*exp (-(exponent q*N)) := by
  have hn : 0 < N := by omega
  have hv (i : (Bool × Fin N) ⊕ Fin N) : Samples hn (route i) := by
    rcases i with ⟨b,a⟩|a
    · exact fixed_samples hN _ _
    exact edge_samples hN _
  have hh := all_samples (by omega) hq hp route hv
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hh
  have hi : (↑(2*N+N):ℝ) ≤ 8*N*N := by
    push_cast
    have hh' : (1:ℝ) ≤ N := by exact_mod_cast hn
    nlinarith
  apply le_trans _ (hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hi (by norm_num)) (exp_pos _).le))
  unfold prob
  apply mono
  intro x
  split
  next h =>
    have hf : ¬ ∀ i, Enough hn (route i) (allowance q N) x := fun hc => h fun _ => hc
    rw [if_pos hf]
  split <;> norm_num

def ordinarySlots (S : Finset (Slot N)) := S.filter eligible

structure Edits (S D : Finset (Slot N)) (y : Draw N → Hue) (p : Law Hue) (q δ : ℝ)
    (M : ℕ) : Prop where
  global_size : D.card + 5*M + 3 ≤ allowance q N
  known : ∀ (hn : 0 < N) i, available hn y i → i ∉ D → i ∈ S
  labels : ∀ i, y (false,i) = 1 → pos i ∉ D → pos i ∈ S
  lengths : ∀ d, diff d ∈ S → 0 < d ∧ d < N
  local_size : ∀ d, diff d ∈ S →
    2*(((D.filter (atEnd d)).card:ℝ) + 5*M) + δ ≤
      (p.mass 1)^2*((N-d:ℕ):ℝ)

theorem Edits.position (h : Edits S D y p q δ M) (hy : routes q y) (a : Fin N) (b : Bool) :
    many (ordinarySlots S) (5*M) (fun Z => Z.card = 4 ∧ Tiled (unitSlot (point b a) + bag Z)) := by
  intro B hb
  have hn := Nat.zero_lt_of_lt a.isLt
  have hh := h.global_size
  have hu := card_union_le D B
  obtain ⟨Z,⟨hc,ht,he⟩,hz⟩ := hy hn (.inl (b,a)) (D ∪ B) (by omega)
  refine ⟨Z,?_,hc,ht⟩
  intro i hi
  obtain ⟨ha,hn'⟩ := hz i hi
  rw [mem_union,not_or] at hn'
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨h.known hn i ha hn'.1,he i hi⟩,hn'.2⟩

theorem Edits.free (h : Edits S D y p q δ M) (hy : stocked q y) (hn : 0 < N) :
    many (ordinarySlots S) (5*M) (fill S none) := by
  intro B hb
  have hh := h.global_size
  have hu := card_union_le D B
  obtain ⟨Z,⟨hc,ht,_,he⟩,hz⟩ := (hy hn).path (D ∪ B) (by omega)
  refine ⟨Z,?_,hc,ht⟩
  intro i hi
  obtain ⟨ha,hn'⟩ := hz i hi
  rw [mem_union,not_or] at hn'
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨h.known hn i ha hn'.1,?_⟩,hn'.2⟩
  have hi' := he i hi
  revert hi'
  cases i <;> exact fun hh' => hh'

theorem Edits.length (h : Edits S D y p q δ M) (hy : routes q y) (hp : pairsOK p δ y)
    {d : ℕ} (hd : diff d ∈ S) :
    many (ordinarySlots S) (5*M) (fun Z => Z.card = 4 ∧ Tiled (unitSlot (diff d) + bag Z)) := by
  intro B hb
  obtain ⟨h₀,h₁⟩ := h.lengths d hd
  have hn : 0 < N := by omega
  let F := D.filter (atEnd d)
  have h₂ : ((F ∪ B).card:ℝ) ≤ (F.card:ℝ) + 5*M := by
    exact_mod_cast (card_union_le F B).trans (Nat.add_le_add_left hb.le _)
  have h₃ := h.local_size d hd
  have hv : 2*((F ∪ B).card:ℝ) < Colour.score (ends N d) y := by
    change 2*((F.card:ℝ)+5*M)+δ ≤ _ at h₃
    linarith only [h₂,h₃,hp d h₁]
  obtain ⟨x,u,hxu,hx,hu,hx',hu',hxB,huB⟩ := pair_survives hv
  have hj : x ≠ u := by rintro rfl;simp [distLabel] at hxu;omega
  have hxs := h.labels x hx' (fun hi => hxB (mem_union_left _ (mem_filter.mpr ⟨hi,hx⟩)))
  have hus := h.labels u hu' (fun hi => huB (mem_union_left _ (mem_filter.mpr ⟨hi,hu⟩)))
  let E := insert (diff d) (D ∪ B)
  have hg := h.global_size
  have he : E.card ≤ allowance q N := by
    have := card_insert_le (diff (N:=N) d) (D ∪ B)
    have := card_union_le D B
    dsimp [E]
    omega
  obtain ⟨_,⟨a,e,hoe,hae,rfl⟩,hf⟩ := hy hn (.inr x) E he
  have hh (i) (hi : i ∈ ({parent a,diff e} : Finset (Slot N))) : i ∈ S ∧ i ∉ B ∧ i ≠ diff d := by
    obtain ⟨ha,hne⟩ := hf i hi
    simp only [E,mem_insert,mem_union,not_or] at hne
    exact ⟨h.known hn i ha hne.2.1,hne.2.2,hne.1⟩
  have hA := hh _ (mem_insert_self _ _)
  have hD := hh _ (mem_insert_of_mem (mem_singleton_self _))
  refine ⟨{parent a,pos x,pos u,diff e},?_,by simp [hj],?_⟩
  · have h₄ : pos x ∉ B := fun he => hxB (mem_union_right _ he)
    have h₅ : pos u ∉ B := fun he => huB (mem_union_right _ he)
    simp [insert_subset_iff,ordinarySlots,eligible,hA.1,hA.2.1,hD.1,hD.2.1,hxs,hus,h₄,h₅,hoe]
  have ht := Tiled.path a x u
  rw [pathBag,hae,hxu] at ht
  simp [bag,hj]
  convert ht using 1
  ac_rfl

theorem Edits.paths (h : Edits S D y p q δ M) (hn : 0 < N)
    (hs : stocked q y) (hy : routes q y) (hp : pairsOK p δ y) :
    abundantPaths (ordinarySlots S) S M := by
  rintro (_ | ⟨i,hi⟩)
  · exact h.free hs hn
  cases i with
  | parent a => exact h.position hy a false
  | pos a => exact h.position hy a true
  | diff d => exact h.length hy hp hi

end RandomTree.Reserve
