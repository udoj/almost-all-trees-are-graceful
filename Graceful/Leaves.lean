import Graceful.Completion

/-! Restoring a deleted leaf. The reflection must use the enlarged interval.
For trees, covering the differences already implies uniqueness. -/
noncomputable section
namespace RandomTree
open Finset SimpleGraph Function
open scoped Classical
variable {V : Type} {n : ℕ}

def Hits (G : SimpleGraph V) (f : V ≃ Fin n) :=
  ∀ d : ℕ, 1 ≤ d → d < n → ∃ u v, G.Adj u v ∧ distLabel (f u) (f v) = d

def CoversFrom (G : SimpleGraph V) (r : V) (n : ℕ) :=
  ∃ f : V ≃ Fin n, (f r).val = 0 ∧ Hits G f

theorem hits_iff {G : SimpleGraph (Fin n)} {f : Equiv.Perm (Fin n)} :
    Hits G f ↔ G.edgeFinset.image (lengthOf f) = Icc 1 (n-1) := by
  constructor
  · intro h
    ext d
    rw [mem_image,mem_Icc]
    constructor
    · rintro ⟨e,he,rfl⟩
      induction e using Sym2.inductionOn with
      | _ i j =>
        have hn := f.injective.ne ((G.mem_edgeSet.mp (mem_edgeFinset.mp he)).ne)
        change 1 ≤ distLabel (f i) (f j) ∧ distLabel (f i) (f j) ≤ n-1
        unfold distLabel
        omega
    rintro ⟨hd,hu⟩
    obtain ⟨u,v,ha,hv⟩ := h d hd (by omega)
    exact ⟨s(u,v),mem_edgeFinset.mpr (G.mem_edgeSet.mpr ha),hv⟩
  intro h d hd hu
  have hm : d ∈ G.edgeFinset.image (lengthOf f) := by
    rw [h,mem_Icc]; omega
  obtain ⟨e,he,hl⟩ := mem_image.mp hm
  induction e using Sym2.inductionOn with
  | _ i j => exact ⟨i,j,G.mem_edgeSet.mp (mem_edgeFinset.mp he),hl⟩

theorem covers_iff {G : SimpleGraph (Fin n)} :
    AllZeros G ↔ ∀ r, CoversFrom G r n := by
  unfold AllZeros CoversFrom
  simp only [hits_iff]

def putBack (l : V) (f : {v // v ≠ l} ≃ Fin n) (v : V) : Fin (n+1) :=
  if h : v = l then Fin.last n else (f ⟨v,h⟩).castSucc

theorem putBack_other (l : V) (f : {v // v ≠ l} ≃ Fin n) (z : {v // v ≠ l}) :
    putBack l f z.val = (f z).castSucc := by
  simp [putBack,z.property]

theorem putBack_bijective (l : V) (f : {v // v ≠ l} ≃ Fin n) : Bijective (putBack l f) := by
  constructor
  · intro u v h
    unfold putBack at h
    split at h <;> split at h
    · exact ‹u = l›.trans ‹v = l›.symm
    · exact False.elim (Fin.castSucc_ne_last _ h.symm)
    · exact False.elim (Fin.castSucc_ne_last _ h)
    exact congrArg Subtype.val (f.injective (Fin.castSucc_inj.mp h))
  intro j
  induction j using Fin.lastCases with
  | last => exact ⟨l,by simp [putBack]⟩
  | cast i =>
    obtain ⟨z,rfl⟩ := f.surjective i
    exact ⟨z.val,putBack_other l f z⟩

theorem reflected_distance (i j : Fin n) :
    distLabel (Fin.revPerm i) (Fin.revPerm j) = distLabel i j := by
  simp only [distLabel,Fin.revPerm_apply,Fin.val_rev]
  omega

theorem reflect_hits {G : SimpleGraph V} {f : V ≃ Fin n} (h : Hits G f) :
    Hits G (f.trans Fin.revPerm) := by
  intro d hd hu
  obtain ⟨u,v,ha,hv⟩ := h d hd hu
  exact ⟨u,v,ha,(reflected_distance _ _).trans hv⟩

/-- Both ways of restoring the marked vertex use the same extension.
Only adjacency to the old zero is needed for the covering statement. -/
theorem restore {G : SimpleGraph V} {l : V} {r : {v // v ≠ l}} (ha : G.Adj l r.val)
    (h : CoversFrom (G.induce {v | v ≠ l}) r n) :
    CoversFrom G r.val (n+1) ∧ CoversFrom G l (n+1) := by
  obtain ⟨f,hz,hh⟩ := h
  let F := Equiv.ofBijective _ (putBack_bijective l f)
  have hl : F l = Fin.last n := by change putBack l f l = _; simp [putBack]
  have hv (u : {v // v ≠ l}) : F u.val = (f u).castSucc := putBack_other l f u
  have hr : (F r.val).val = 0 := by rw [hv];exact hz
  have hu : Hits G F := by
    intro d hd hd'
    by_cases he : d = n
    · refine ⟨l,r.val,ha,?_⟩
      rw [hl,distLabel,hr,Fin.val_last]
      omega
    obtain ⟨u,v,ha',he'⟩ := hh d hd (by omega)
    refine ⟨u.val,v.val,ha',?_⟩
    rw [hv,hv]
    exact he'
  exact ⟨⟨F,hr,hu⟩,⟨F.trans Fin.revPerm,
    by simp only [Equiv.trans_apply,hl,Fin.revPerm_apply,Fin.rev_last,Fin.val_zero],
    reflect_hits hu⟩⟩

end RandomTree
