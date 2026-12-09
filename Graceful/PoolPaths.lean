import Graceful.EdgeChoices

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

def small (m d : ℕ) := 0 < d ∧ 10*d ≤ 9*m

def regular (U : Slots m) := univ.filter fun i : ↥U => ¬largeDiff (m+1) i.val

def short (z : Triple (m+1)) :=
  small m (distLabel z.1 z.2.1) ∧ small m (distLabel z.2.1 z.2.2)

def specified (z : Triple (m+1)) : Slot (m+1) → Prop
  | parent a => z.1 = a ∧ short z
  | pos x => z.2.1 = x ∧ short z
  | diff d => z.2.1.val ∈ middle (m-d) ∧ z.2.2.val = z.2.1.val+d ∧
    z.1 = move z.2.1 (distLabel z.1 z.2.1) ∧ small m (distLabel z.1 z.2.1)

def family (U : Slots m) (i : ↥U) := univ.filter fun e : PathIn U => specified e.val i.val

variable {a x y : Label m} {i l : ↥U} {e : PathIn U} {d : ℕ}

theorem mem_block : l ∈ block U e ↔ l.val = parent e.val.1 ∨ l.val = pos e.val.2.1 ∨
    l.val = pos e.val.2.2 ∨ l.val = diff (distLabel e.val.1 e.val.2.1) ∨
    l.val = diff (distLabel e.val.2.1 e.val.2.2) := by
  simp only [block,within,mem_filter,mem_univ,true_and,slots,mem_image]
  constructor
  · rintro ⟨s,rfl'⟩
    fin_cases s
    · exact Or.inl rfl'.symm
    · exact Or.inr (Or.inl rfl'.symm)
    · exact Or.inr (Or.inr (Or.inl rfl'.symm))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl'.symm)))
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl'.symm)))
  rintro (h|h|h|h|h)
  · exact ⟨0,h.symm⟩
  · exact ⟨1,h.symm⟩
  · exact ⟨2,h.symm⟩
  · exact ⟨3,h.symm⟩
  exact ⟨4,h.symm⟩

theorem make_path (ha : parent a ∈ U) (hx : pos x ∈ U) (hy : pos y ∈ U)
    (hu : diff (distLabel a x) ∈ U) (hv : diff (distLabel x y) ∈ U)
    (hp : 0 < distLabel x y) (hne : distLabel a x ≠ distLabel x y) :
    ∃ e : PathIn U, e.val = (a,x,y) := by
  have he : x ≠ y := by rintro rfl; simp [distLabel] at hp
  refine ⟨⟨(a,x,y),mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩,rfl⟩
  · rintro u hh
    obtain ⟨s,_,rfl⟩ := mem_image.mp hh
    fin_cases s
    · exact ha
    · exact hx
    · exact hy
    · exact hu
    exact hv
  intro s t h
  fin_cases s <;> fin_cases t <;> simp [entry,he,Ne.symm he,hne,Ne.symm hne] at h ⊢

theorem ordinary_path (h : short e.val) : ordinary (regular U) e := by
  intro l hl
  obtain ⟨⟨_,hu⟩,_,hv⟩ := h
  rw [regular,mem_filter]
  refine ⟨mem_univ _,?_⟩
  rcases mem_block.mp hl with hh|hh|hh|hh|hh <;> rw [hh] <;> simp [largeDiff] <;> omega

theorem fam_spec (h : e ∈ family U i) : specified e.val i.val := (mem_filter.mp h).2

theorem through (i : ↥U) (e : PathIn U) (h : e ∈ family U i) : i ∈ block U e := by
  have he := fam_spec h
  rw [mem_block]
  cases hi : i.val <;> rw [hi] at he <;> simp only [specified] at he
  · exact .inl (congrArg _ he.1.symm)
  · exact .inr (.inl (congrArg _ he.1.symm))
  exact .inr (.inr (.inr (.inr (congrArg _ (by have := he.2.1; unfold distLabel;omega)))))

theorem other (i : ↥U) (e : PathIn U) (h : e ∈ family U i)
    (l : ↥U) (hl : l ∈ block U e) (hne : l ≠ i) : l ∈ regular U := by
  have he := fam_spec h
  cases hi : i.val <;> rw [hi] at he <;> simp only [specified] at he
  · exact ordinary_path he.2 hl
  · exact ordinary_path he.2 hl
  have hu := he.2.2.2.2
  have hx := he.2.1
  rw [regular,mem_filter]
  refine ⟨mem_univ _,?_⟩
  rcases mem_block.mp hl with hh|hh|hh|hh|hh <;> rw [hh] <;> simp [largeDiff]
  · omega
  exact (hne (Subtype.ext (by rw [hh,hi];congr 1;unfold distLabel;omega))).elim

end RandomTree.Supply
