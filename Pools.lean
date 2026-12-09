import SeparatorBound

noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Shapes
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {z : Fin n}
    {U W A B : Finset (Fin n)}

def volume (k : ℕ) := (k+2)^12
def Clean (G : SimpleGraph (Fin n)) (k : ℕ) (U : Finset (Fin n)) :=
  ∀ i ∈ U, ∀ j, Near G 24 i j → G.degree j ≤ k

theorem Clean.near_root (h : Clean G k U) (z : Fin n) :
    (U ∩ zone G 12 {z}).card ≤ volume k := by
  rcases eq_empty_or_nonempty (U ∩ zone G 12 {z}) with he|⟨i,hi⟩
  · simp [he]
  obtain ⟨hu,hh⟩ := mem_inter.mp hi
  obtain ⟨j,hj,hji⟩ := in_zone.mp hh
  rw [mem_singleton] at hj
  subst j
  have hc := local_zone G k 12 {z} (by
    intro j hj v hv
    rw [mem_singleton] at hj
    subst j
    exact h i hu v (hji.symm.trans hv))
  exact (card_le_card inter_subset_right).trans (by simpa [volume] using hc)

theorem Clean.region (ht : G.IsTree) (z : Fin n) (h : Clean G k U) {d : ℕ}
    (hd : 0 < d) (hb : (n-U.card)*(4*d) ≤ n) (hm : volume k*(4*d) ≤ n) :
    ∃ W ⊆ U, Region G z W (4*d) k ∧ n-W.card ≤ n/d ∧ ∀ v ∈ W, ¬ Near G 12 z v := by
  obtain ⟨R⟩ := rooted ht z
  let A := U \ zone G 12 {z}
  obtain ⟨W,hw,hs,hl⟩ := R.separator (4*d) A
  have hu : W ⊆ U := hw.trans sdiff_subset
  have ha (v) (hv : v ∈ W) : ¬ Near G 12 z v :=
    fun hh => (mem_sdiff.mp (hw hv)).2 (in_zone.mpr ⟨z,mem_singleton_self _,hh⟩)
  refine ⟨W,hu,⟨hs,fun v hv hh => ha v hv (hh.mono (by decide)),?_⟩,?_,ha⟩
  · intro v _ hv
    refine ⟨v,fun i hi he => ?_⟩
    exact (not_le_of_gt hv (h _ (hu hi) v (((Near.refl (i:=0) i).append he.symm).mono (by decide)))).elim
  have hdif : U.card - A.card ≤ volume k := by
    have hi := card_sdiff_add_card_inter U (zone G 12 {z})
    have h' := h.near_root z
    unfold A;omega
  have hn : A.card ≤ n := by simpa using card_le_univ A
  have hh : n-W.card ≤ (n-U.card)+volume k+(A.card-W.card) := by omega
  have hl' := (Nat.mul_le_mul_left (A.card-W.card) (Nat.le_succ (4*d))).trans (hl.trans hn)
  have hx := Nat.mul_le_mul_right (4*d) hh
  rw [add_mul,add_mul,← mul_assoc,mul_right_comm _ 4 d] at hx
  rw [mul_left_comm] at hb hm hl'
  apply (Nat.le_div_iff_mul_le hd).2
  nlinarith only [hx,hb,hm,hl']

theorem add_sites (h : Clean G k W) (ha : ∀ v ∈ W, ¬ Near G 12 z v)
    (hf : Separated G z k B) (hs : A ⊆ W) (r : ℕ)
    (hn : volume k*(B.card+r) ≤ A.card) :
    ∃ P ⊆ A, P.card = r ∧ Disjoint B P ∧ Separated G z k (B ∪ P) := by
  induction r with
  | zero => exact ⟨∅,empty_subset _,rfl,disjoint_empty_right _,by simpa using hf⟩
  | succ r ih =>
    have hm : 0 < volume k := by unfold volume;positivity
    rw [← Nat.add_assoc, Nat.mul_succ] at hn
    obtain ⟨P,hP,hc,hd,he⟩ := ih (by omega)
    have hz : (zone G 12 (B ∪ P)).card < A.card := by
      have hh := local_zone G k 12 (B ∪ P) he.bounded
      rw [card_union_of_disjoint hd,hc] at hh
      change _ ≤ volume k * _ at hh
      omega
    obtain ⟨x,hx,hv⟩ := not_subset.mp (fun hh => not_le_of_gt hz (card_le_card hh))
    have far (v) (hh : v ∈ B ∪ P) : ¬ Near G 12 v x :=
      fun hx' => hv (in_zone.mpr ⟨v,hh,hx'⟩)
    have hn' : x ∉ B ∪ P := fun hu => far x hu (Near.refl _)
    refine ⟨insert x P,insert_subset hx hP,?_,?_,?_⟩
    · rw [card_insert_of_not_mem (fun hi => hn' (mem_union_right _ hi)),hc]
    · exact disjoint_insert_right.mpr ⟨fun hi => hn' (mem_union_left _ hi),hd⟩
    rw [union_insert]
    refine ⟨?_,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ha i (hs hx)
      exact he.away _ hi
    · intro i hi j hj hh
      rcases mem_insert.mp hi with rfl|hi₁ <;> rcases mem_insert.mp hj with rfl|hj₁
      · rfl
      · exact (far _ hj₁ hh.symm).elim
      · exact (far _ hi₁ hh).elim
      exact he.apart _ hi₁ _ hj₁ hh
    intro i hi v hv'
    rcases mem_insert.mp hi with rfl|hi
    · exact h _ (hs hx) _ (hv'.mono (by decide))
    exact he.bounded i hi v hv'

end RandomTree.Prune
