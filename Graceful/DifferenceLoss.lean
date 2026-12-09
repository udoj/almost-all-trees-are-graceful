import Graceful.PositionLoss

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

open Prune Prune.Periodic
variable {k s b t d n j : ℕ} {G : SimpleGraph (Fin (m+1))} {z : Fin (m+1)}
    {Λ : Layout G z k r s b K t} {Q : Finset (Label m)} {W : Prefix Λ.first Q n}
    {x : Index m → Hue} {δ : ℝ} {M : Matched Λ d x}
    {A : Assigned M} {F : Filled A.next}

theorem still_free (F : Filled A.next) : (filledCore F).D ⊆ leftOver M := by
  have hag : Set.EqOn F.g M.f ↑M.A :=
    fun _ hi => (F.ext.agree (A.contains hi)).trans (A.same hi)
  intro a ha
  obtain ⟨hd,hn⟩ := mem_sdiff.mp ha
  refine mem_sdiff.mpr ⟨hd,fun hu => hn ?_⟩
  obtain ⟨e,he,rfl⟩ := mem_image.mp hu
  exact mem_image.mpr ⟨e,internal_mono G M.inside he,same_length G hag he⟩

theorem FirstBounds.spent_diff (h : FirstBounds W M p q δ j)
    (F : Filled A.next) {a : ℕ} (ha : a ∈ originalD j x \ (filledCore F).D) :
    a ∈ (internal G Λ.cut.C \ internal G M.A).image (partialLength F.g) ∧
      4*a ≤ 3*(m+1) := by
  obtain ⟨h₀,hn⟩ := mem_sdiff.mp ha
  obtain ⟨hi,hu⟩ := mem_sdiff.mp (h.saved h₀)
  have hv : a ∈ lengths G Λ.cut.C F.g :=
    Classical.byContradiction fun h' => hn (mem_sdiff.mpr ⟨hi,h'⟩)
  obtain ⟨e,he,rfl⟩ := mem_image.mp hv
  have hnew : e ∉ internal G A.next.A := by
    intro hh
    apply hu
    rw [← A.dif]
    exact mem_image.mpr ⟨e,hh,(same_length G F.ext.agree hh).symm⟩
  refine ⟨mem_image.mpr ⟨e,mem_sdiff.mpr ⟨he,fun h' => hnew (internal_mono G A.contains h')⟩,rfl⟩,?_⟩
  obtain ⟨i,hi',he'⟩ := mem_image.mp (F.ext.dif e he hnew)
  rw [← he']
  exact (mem_filter.mp hi').2.2.1

theorem FirstBounds.diff_error (h : FirstBounds W M p q δ j) (hq : 0 < q)
    (F : Filled A.next) {l : ℕ} (hl : j ≤ l) (hm : l ≤ m) :
    ((top m l (changes ((filledCore F).D ∩ Icc 1 (m-j)) (originalD j x))).card:ℝ) ≤
      tol q/2*l := by
  let V := (leftOver M ∩ Icc 1 (m-j)) \ originalD j x
  let Z := originalD j x \ (filledCore F).D
  have hs : changes ((filledCore F).D ∩ Icc 1 (m-j)) (originalD j x) ⊆ V ∪ Z := by
    intro a ha
    rcases mem_union.mp ha with ha|ha
    · obtain ⟨hv,hz⟩ := mem_sdiff.mp ha
      obtain ⟨hd,hi⟩ := mem_inter.mp hv
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨still_free F hd,hi⟩,hz⟩)
    obtain ⟨hv,hz⟩ := mem_sdiff.mp ha
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨hv,fun e => hz (mem_inter.mpr ⟨e,(mem_filter.mp hv).1⟩)⟩)
  have hsub : top m l (changes ((filledCore F).D ∩ Icc 1 (m-j)) (originalD j x)) ⊆
      top m l V ∪ top m l Z := by
    unfold top
    rw [← filter_union]
    exact filter_subset_filter _ hs
  have hz : ((top m l Z).card:ℝ) ≤ tol q*l/4 := by
    by_cases hm' : m ≤ 8*l
    · have hi : Z ⊆ (internal G Λ.cut.C \ internal G M.A).image (partialLength F.g) :=
        fun _ ha => (h.spent_diff F ha).1
      have hh := (card_le_card (filter_subset (fun a => m-a ≤ l) Z)).trans ((card_le_card hi).trans card_image_le)
      have hv : (m:ℝ) ≤ 8*l := by exact_mod_cast hm'
      refine (Nat.cast_le.mpr hh).trans (h.edges.trans ?_)
      linarith only [mul_le_mul_of_nonneg_left hv (tol_pos hq).le,
        mul_nonneg (tol_pos hq).le (Nat.cast_nonneg (α:=ℝ) l)]
    have he : top m l Z = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro a ha
      obtain ⟨ha',he⟩ := mem_filter.mp ha
      have := (h.spent_diff F ha').2
      have := h.room
      omega
    rw [he,card_empty,Nat.cast_zero]
    have := tol_pos hq
    positivity
  have hcard := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hsub).trans (card_union_le _ _))
  rw [Nat.cast_add] at hcard
  refine hcard.trans ((add_le_add (h.ends l hl hm) hz).trans ?_)
  exact le_of_eq (by ring)

theorem FirstBounds.targets (h : FirstBounds W M p q δ j) (hj : 20*j ≤ m)
    (F : Filled A.next) : Targets p δ n (over (m:=m) j (filledCore F).D) := by
  have hs : over (m:=m) j (filledCore F).D ⊆ over (m:=m) j (leftOver M) :=
    image_subset_image (filter_subset_filter _ (still_free F))
  have hc : ((4*(over (m:=m) j (filledCore F).D).card:ℕ):ℝ) ≤
      ((4*(over (m:=m) j (leftOver M)).card:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_left _ (card_le_card hs))
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨hd,ha'⟩ := mem_filter.mp ha
  obtain ⟨hm,hn⟩ := mem_sdiff.mp (still_free F hd)
  have hu := (mem_Icc.mp hm).2
  have hh : a < m+1-(4+28*n) := by
    by_contra! hv
    apply hn
    apply h.initial
    rw [W.interval]
    exact mem_Icc.mpr ⟨hv,hu⟩
  have := h.start
  refine ⟨m-a,by congr 1;omega,by omega,by omega,by omega,?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num)) le_rfl).trans (h.pairs.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact_mod_cast (show (4+28*n)/840 ≤ (m-a)/840 by omega)

end RandomTree.Supply
