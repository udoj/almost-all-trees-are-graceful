import Graceful.LinkCounts

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

def gap (d s : ℕ) := d-s+(s-d)
def compatible (d s : ℕ) := d ≠ s ∧ 2*d ≠ s ∧ 2*s ≠ d
def translated (m d s a : ℕ) : Slots m :=
  {parent (lab m a),pos (lab m (a+d)),pos (lab m (a+s))}
def diffLinks (U : Slots m) (k : ℕ) :=
  ∀ d s, small m d → small m s → compatible d s → diff (gap d s) ∈ U →
    links U k (diff d) (diff s)

variable {d s j : ℕ}

theorem pair_from_shift (hd : small m d) (hs : small m s) (hc : compatible d s)
    (hg : diff (gap d s) ∈ U) (hu : diff d ∈ U) (hv : diff s ∈ U)
    (hj : j ∈ range (m/16)) (ht : translated m d s j ⊆ U) :
    ∃ e e' : PathIn U, reflectPair 2 e.val e'.val ∧ focus 2 e.val = diff d ∧
      focus 2 e'.val = diff s ∧ short e.val ∧ short e'.val ∧ e.val.1.val = j := by
  let a := lab m j
  let x := lab m (j+d)
  let y := lab m (j+s)
  have h := mem_range.mp hj
  obtain ⟨hn,h1,h2⟩ := hc
  have hd' := hd
  have hs' := hs
  unfold small at hd' hs'
  have ha : a.val = j := lab_val (by omega)
  have hx : x.val = j+d := lab_val (by omega)
  have hy : y.val = j+s := lab_val (by omega)
  have hax : distLabel a x = d := by unfold distLabel;rw [ha,hx];omega
  have hay : distLabel a y = s := by unfold distLabel;rw [ha,hy];omega
  have hxy : distLabel x y = gap d s := by unfold distLabel gap;rw [hx,hy];omega
  have hyx := (dist_symm _ _).trans hxy
  have hgap : small m (gap d s) := by unfold small gap;omega
  have hu' : parent a ∈ U := ht (by simp [translated,a])
  have hx' : pos x ∈ U := ht (by simp [translated,x])
  have hy' : pos y ∈ U := ht (by simp [translated,y])
  obtain ⟨e,he⟩ := make_path hu' hx' hy' (by rw [hax]; exact hu) (by rw [hxy];exact hg)
    (by rw [hxy];exact hgap.1) (by rw [hax,hxy];unfold gap;omega)
  obtain ⟨e',he'⟩ := make_path hu' hy' hx' (by rw [hay];exact hv) (by rw [hyx];exact hg)
    (by rw [hyx];exact hgap.1) (by rw [hay,hyx];unfold gap;omega)
  refine ⟨e,e',?_⟩
  rw [he,he']
  simp only [focus,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,
    if_false,short,hax,hay,hxy,hyx]
  exact ⟨by rfl,trivial,trivial,⟨hd,hgap⟩,⟨hs,hgap⟩,ha⟩

variable (a : Size m K q ξ p)
include a

theorem Size.shift (hd : Supply.small m d) (hs : Supply.small m s) (hc : compatible d s) :
    Risk (m:=m) p K q ξ 1 (fun U => diff (gap d s) ∈ U → links U (count m q) (diff d) (diff s)) := by
  let S := range (m/16)
  have hb (d : ℕ) (hh : Supply.small m d) (i : ℕ) (hi : i ∈ S) : i+d ≤ m := by
    have := mem_range.mp hi
    unfold Supply.small at hh;omega
  have hr : Requests K m 3 S (translated m d s) := by
    refine ⟨by have := a.upper;omega,by decide,?_,?_,?_⟩
    · have h1 := (thin_empty (m:=m) S).num true (f:=fun i => i+s)
        (hb s hs) (fun _ _ _ _ h => Nat.add_right_cancel h)
      have h2 := h1.num true (f:=fun i => i+d) (hb d hd)
        (fun _ _ _ _ h => Nat.add_right_cancel h)
      exact h2.num false (f:=id) (fun i hi => (Nat.le_add_right _ _).trans (hb d hd i hi))
        injective_id.injOn
    · intro i _ u hu
      simp only [translated,mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl
      · exact valid_site false _ (.inl (by omega))
      · exact valid_site true _ (.inl (by omega))
      exact valid_site true _ (.inl (by omega))
    intro i hi
    have h (d : ℕ) (hh : Supply.small m d) : lab m i ≠ lab m (i+d) := by
      have he := hb d hh i hi
      have hp := hh.1
      simp only [ne_eq,Fin.ext_iff,lab_val he,lab_val (show i ≤ m by omega)];omega
    simp [Reserve.Coherent,translated,draw,tint,h d hd,h s hs,Ne.symm (h d hd),Ne.symm (h s hs)]
  have hm := a.N
  refine (a.enough hr (by unfold S;rw [card_range];omega)).weaken ?_
  intro V hv hg
  refine count_links (S:=kept S (translated m d s) V) (by omega) (fun z => z.1.val) ?_
  intro hu hw j hj
  obtain ⟨h1,h2⟩ := mem_filter.mp hj
  exact pair_from_shift hd hs hc hg hu hw h1 h2

theorem Size.differences :
    Risk (m:=m) p K q ξ ((m+1)*(m+1)*1) (fun U => diffLinks U (count m q)) := by
  let F := fun (z : Label m × Label m) (U : Slots m) =>
    Supply.small m z.1.val → Supply.small m z.2.val → compatible z.1.val z.2.val →
      diff (gap z.1.val z.2.val) ∈ U → links U (count m q) (diff z.1.val) (diff z.2.val)
  have hh (z : Label m × Label m) : Risk p K q ξ 1 (F z) := by
    by_cases h : Supply.small m z.1.val ∧ Supply.small m z.2.val ∧ compatible z.1.val z.2.val
    · exact (a.shift h.1 h.2.1 h.2.2).weaken fun _ hw _ _ _ => hw
    exact Risk.trivial fun _ h1 h2 h3 => (h ⟨h1,h2,h3⟩).elim
  have hr := Risk.all (F:=F) hh
  simp only [Label,Fintype.card_prod,Fintype.card_fin] at hr
  refine hr.weaken ?_
  intro V h d s hd hs
  exact h (⟨d,by unfold Supply.small at hd;omega⟩,⟨s,by unfold Supply.small at hs;omega⟩) hd hs

end RandomTree.Supply
