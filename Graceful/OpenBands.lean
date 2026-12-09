import Graceful.StarLabel

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
open Prune.Periodic
variable {D T H h R M i : ℕ}
variable {P side : Bool} {x : V m}

variable {G : SimpleGraph (V m)} {z : V m} {Λ : Layout G z k r s b K t}
    {W : FixedPart Λ n} {I : Type} {a : ℝ} {L : ℕ}

structure EndsFree (W : FixedPart Λ n) (P : Bool) : Prop where
  inner : ∀ x ∈ W.initial.X.pos, 4*ends x ≤ 3*(4+28*n)+100
  holes : ∀ s x, 4*offsetAt s x < m+1 → 7*n+30 ≤ offsetAt s x →
    (offsetAt s x - pad P s)%21 ∈ Pendant.Table.free s → x ∉ W.initial.X.pos

theorem prefix_holes (W : FixedPart Λ n) (hm : 128*n+100 ≤ m+1) :
    ∃ P, EndsFree W P := by
  obtain ⟨P,hP⟩ := W.initial.positions
  refine ⟨P,?_,?_⟩
  · intro x hx
    have table {a : EndSlot} (ha : Pendant.Table.Inside n a)
        (he : x = value z P a) : 4*ends x ≤ 3*(4+28*n)+100 := by
      have hv := as_int z P hm ha
      rw [← he] at hv
      obtain ⟨ha,hu⟩ := ha
      unfold ends
      simp only [Pendant.Table.label,Pendant.Table.shift] at hv
      split_ifs at hv <;> omega
    rcases hP x hx with he|⟨i,hi|hi⟩
    · obtain ⟨v,hv,he⟩ := mem_image.mp he
      have h : x.val ∈ used Λ.first.A Λ.first.f := mem_image.mpr ⟨v,hv,congrArg Fin.val he⟩
      rw [Λ.first.positions,Prune.slots] at h
      simp only [mem_insert,mem_singleton] at h
      unfold ends;split_ifs at h <;> omega
    · exact table (Periodic.inside i).1 hi
    exact table (Periodic.inside i).2 hi
  intro s x hs hl hf
  have := pad_le P s
  exact unused hm W.initial hP hs (by omega) (by omega) hf

structure Geometry (m D h j T : ℕ) : Prop where
  width : Width D
  sep : 2*h+100 ≤ j
  thin : 5*D ≤ j
  cut : 2*j ≤ T
  size : 10*T ≤ m

theorem Geometry.safe {hd : 0 < D} (geo : Geometry m D (4+28*n) j T)
    (hv : EndsFree W P) (hi : i ∈ plain m D T)
    (hx : (forestLaw m D i hd side).mass x ≠ 0) :
    x ∉ W.initial.X.pos := by
  obtain ⟨_,_,_,_,h₁,h₂⟩ := forest_support hd hi hx
  intro he
  have hh := hv.inner x he
  unfold ends at hh
  have := geo.sep;have := geo.cut;omega

theorem Geometry.safe_center {hD : Width D} (geo : Geometry m D (4+28*n) j T)
    (hv : EndsFree W P) (hi : i ∈ grid D (4+28*n) j T)
    (hx : (centerLaw m D (4+28*n) i hD P side).mass x ≠ 0) :
    x ∉ W.initial.X.pos := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := center_bounds hi geo.size hx
  have := (grid_mem hD).mp hi
  have := hD.big
  have := geo.size
  by_cases hl : 4*(D*i) < 3*(4+28*n)
  · exact hv.holes side x (by omega) (by omega) (h₃ hl)
  intro he
  have hh := hv.inner x he
  rw [ends_eq x side (by omega)] at hh
  omega

theorem Geometry.safe_leaf {hD : Width D} (geo : Geometry m D (4+28*n) j T)
    (hv : EndsFree W P) (hi : i ∈ grid D (4+28*n) j T)
    (hx : (leafLaw m D i hD side).mass x ≠ 0) :
    x ∉ W.initial.X.pos := by
  intro he
  have hh := hv.inner x he
  have hg := leaf_bounds hi geo.size hx
  have := geo.size
  rw [ends_eq x (!side) (by omega)] at hh
  omega

end RandomTree.Supply.Box
