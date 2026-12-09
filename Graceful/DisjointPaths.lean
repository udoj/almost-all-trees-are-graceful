import Graceful.Packets

noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Slot Colour
open scoped Classical
variable {N k M : ℕ} {A B : Finset (Slot N)} {W : Finset (Finset (Slot N))}
    {P : Task N} {a δ : ℝ}

def many (A : Finset (Slot N)) (m : ℕ) (P : Task N) :=
  ∀ B : Finset (Slot N), B.card < m → ∃ Z ⊆ A \ B, P Z

theorem pack_of_many (h : many A (5*M) P) (hv : ∀ Z, P Z → 1 ≤ Z.card ∧ Z.card ≤ 5) :
    ∃ W, Pack A W ∧ W.card = M ∧ ∀ Z ∈ W, P Z := by
  induction M with
  | zero => exact ⟨∅,by simp [Pack],rfl,by simp⟩
  | succ M ih =>
    obtain ⟨W,⟨hw,hi⟩,hm,hp⟩ := ih (fun B hb => h B (by omega))
    let F := W.biUnion id
    have hf : F.card ≤ 5*M := by
      apply card_biUnion_le.trans
      refine (sum_le_sum (g:=fun _ => 5) (fun Z hz => (hv Z (hp Z hz)).2)).trans ?_
      simp [hm,mul_comm]
    obtain ⟨Z,hz,hz'⟩ := h F (by omega)
    have hh (i) (h₁ : i ∈ Z) (T) (h₂ : T ∈ W) : i ∉ T :=
      fun he => (mem_sdiff.mp (hz h₁)).2 (mem_biUnion.mpr ⟨T,h₂,he⟩)
    have hn : Z ∉ W := by
      obtain ⟨i,hi⟩ := card_pos.mp (hv Z hz').1
      exact fun he => hh i hi Z he hi
    refine ⟨insert Z W,⟨?_,?_⟩,by rw [card_insert_of_not_mem hn,hm],?_⟩
    · intro T hT
      rcases mem_insert.mp hT with rfl|hT
      · exact hz.trans sdiff_subset
      exact hw T hT
    · intro i
      by_cases hx : i ∈ Z
      · have ht : W.filter (fun T => i ∈ T) = ∅ :=
          filter_eq_empty_iff.mpr (hh i hx)
        simp [filter_insert,hx,ht]
      simpa [filter_insert,hx] using hi i
    intro T hT
    rcases mem_insert.mp hT with rfl|hT
    · exact hz'
    exact hp T hT

theorem Pack.hit (h : Pack A W) {Q : Finset (Slot N)} (hs : ∀ Z ∈ W, P Z)
    (hm : M ≤ (W.filter fun Z => Z ⊆ Q).card) : many Q M P := by
  intro B hb
  let K := B.biUnion fun i => W.filter fun Z => i ∈ Z
  have hk : K.card ≤ B.card := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s:=B) (f:=fun i => (W.filter fun Z => i ∈ Z).card)
      (g:=fun _ => 1) (fun i _ => h.2 i)
  obtain ⟨Z,hz,hn⟩ := exists_mem_not_mem_of_card_lt_card ((hk.trans_lt hb).trans_le hm)
  obtain ⟨hz,hq⟩ := mem_filter.mp hz
  refine ⟨Z,?_,hs Z hz⟩
  intro i hi
  exact mem_sdiff.mpr ⟨hq hi,fun he => hn (mem_biUnion.mpr
    ⟨i,he,mem_filter.mpr ⟨hz,hi⟩⟩)⟩

theorem close.many {Q : Finset (Slot N)} (hc : close W Q a δ) (hw : Pack A W)
    (hp : ∀ Z ∈ W, P Z) (hs : ∀ Z ∈ W, Z.card ≤ 5) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : (k:ℝ)+δ ≤ W.card*a^5) : many Q k P := by
  have hh : (W.card:ℝ)*a^5 ≤ ∑ Z ∈ W, a^Z.card := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun Z hz => pow_le_pow_of_le_one ha.1 ha.2 (hs Z hz)
  have ht := (abs_lt.mp hc).1
  have hi : (k:ℝ) ≤ ((W.filter fun Z => Z ⊆ Q).card:ℝ) := by linarith only [hb,hh,ht]
  exact hw.hit hp (by exact_mod_cast hi)

def singles (B : Finset (Slot N)) := B.image fun i => ({i} : Finset (Slot N))

theorem pack_singles (hb : B ⊆ A) : Pack A (singles B) := by
  constructor
  · intro Z hZ
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hZ
    exact singleton_subset_iff.mpr (hb hi)
  intro i
  refine card_le_one.mpr ?_
  intro X hx Y hy
  obtain ⟨hx,hi⟩ := mem_filter.mp hx
  obtain ⟨hy,hj⟩ := mem_filter.mp hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hy
  rw [← mem_singleton.mp hi,← mem_singleton.mp hj]

theorem close.singles_count {Q : Finset (Slot N)} (h : close (singles B) Q a δ) :
    |((B ∩ Q).card:ℝ) - B.card*a| < δ := by
  have hi : Injective (fun i : Slot N => ({i} : Finset (Slot N))) := fun _ _ he =>
    singleton_injective he
  have he : (singles B).filter (fun Z => Z ⊆ Q) = singles (B ∩ Q) := by
    rw [singles,filter_image,singles]
    simp [singleton_subset_iff,filter_mem_eq_inter]
  unfold close at h
  rw [he,singles,singles,card_image_of_injective _ hi,sum_image hi.injOn] at h
  simpa using h

end RandomTree.Reserve
