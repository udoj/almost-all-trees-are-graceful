import Graceful.GreedyChoice

/-! The greedy stage. Its cost is measured by actual vertices and edges,
so high degrees do not multiply the step count. -/
noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function
open scoped Classical
variable {N K : ℕ} {G : SimpleGraph (Fin N)} {A B I W P : Finset (Fin N)} {D : Finset ℕ}
    {f : Fin N → Fin N} {v z : Fin N}

def Orderable (G : SimpleGraph (Fin N)) (A W : Finset (Fin N)) (K : ℕ) :=
  ∀ B ⊆ W, A ⊆ B → (B \ A).Nonempty → ∃ v ∈ B \ A, (previous G (B.erase v) v).card ≤ K

def Enough (P : Finset (Fin N)) (D : Finset ℕ) (K c : ℕ) :=
  ∀ C : Finset (Fin N), C.card ≤ K → c < (candidates P D C).card

def expense (G : SimpleGraph (Fin N)) (A W : Finset (Fin N)) (K : ℕ) :=
  (W \ A).card + 2*K*(internal G W \ internal G A).card

theorem greedy (hf : Valid G A f) (hw : A ⊆ W) (ho : Orderable G A W K)
    (hp : Disjoint P (A.image f)) (hd : Disjoint D (lengths G A f))
    (he : Enough P D K (expense G A W K)) :
    ∃ g, Extension G A W f g P D := by
  suffices ∀ B : Finset (Fin N), B ⊆ W → A ⊆ B → ∃ g, Extension G A B f g P D from
    this W Subset.rfl hw
  intro B
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro hb ha
    by_cases h : B = A
    · subst B
      exact ⟨f,Subset.rfl,hf,fun _ _ => rfl,fun _ hi hn => (hn hi).elim,
        fun _ hi hn => (hn hi).elim⟩
    have hn : (B \ A).Nonempty := by
      obtain ⟨i,hi,hi'⟩ := not_subset.mp (show ¬B ⊆ A from fun hh => h (Subset.antisymm hh ha))
      exact ⟨i,mem_sdiff.mpr ⟨hi,hi'⟩⟩
    obtain ⟨v,hv,hk⟩ := ho B hb ha hn
    obtain ⟨hv',hv''⟩ := mem_sdiff.mp hv
    have hs := (erase_subset v B).trans hb
    have ha' : A ⊆ B.erase v := fun i hi =>
      mem_erase.mpr ⟨fun h' => hv'' (h' ▸ hi),ha hi⟩
    obtain ⟨g,hg⟩ := ih _ (erase_ssubset hv') hs ha'
    let C := (previous G (B.erase v) v).image g
    have hc : C.card ≤ K := card_image_le.trans hk
    have he' : (B.erase v \ A).card + 2*C.card*(internal G (B.erase v) \ internal G A).card <
        (candidates P D C).card := by
      apply lt_of_le_of_lt _ (he C hc)
      exact Nat.add_le_add (card_le_card (sdiff_subset_sdiff hs Subset.rfl))
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hc)
          (card_le_card (sdiff_subset_sdiff (internal_mono G hs) Subset.rfl)))
    obtain ⟨x,hx,hx',hh⟩ := choose_fresh hg hp hd he'
    have hx'' := hg.ok.step (not_mem_erase v B) hx' hx (fun i hi => hh _ (mem_image_of_mem g hi))
    have hext := hg.chain hx''
    rw [insert_erase hv'] at hext
    exact ⟨_,hext⟩

end RandomTree.Prune
