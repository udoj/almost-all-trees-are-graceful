import Graceful.LinkCounts

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

variable {a c x y : Label m}

structure Aligned (a c x y : Label m) : Prop where
  sum : a.val+c.val = x.val+y.val
  different : x ≠ y
  first : small m (distLabel a x)
  second : small m (distLabel x y)
  third : small m (distLabel a y)
  ne₁ : distLabel a x ≠ distLabel x y
  ne₂ : distLabel a x ≠ distLabel a y

theorem aligned (hac : a.val < c.val)
    (hS : a.val+c.val = x.val+y.val)
    (hin : m+1 ≤ 10*y.val ∧ 10*x.val ≤ 9*(m+1))
    (hO : y.val < x.val ∧ a.val < x.val ∧ y.val ≠ a.val) :
    Aligned a c x y := by
  refine ⟨hS,by simp only [ne_eq,Fin.ext_iff];omega,?_,?_,?_,?_,?_⟩ <;>
    simp only [small,distLabel] <;> omega

def labelTest (b : Bool) (a x y : Label m) : Slots m :=
  {site (!b) x,pos y,diff (distLabel a x),
    diff (if b then distLabel a y else distLabel x y)}

theorem valid_labelTest (h : Aligned a c x y) (hk : 10*K ≤ m) (b : Bool) :
    (∀ u ∈ labelTest b a x y, validAt K m u) ∧
      Reserve.Coherent (Nat.succ_pos m) (labelTest b a x y) := by
  constructor
  · intro u hu
    simp only [labelTest,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · exact valid_site _ _ (.inl (by omega))
    · exact valid_site true _ (.inl (by omega))
    · exact valid_diff h.first.1 h.first.2 hk
    split
    · exact valid_diff h.third.1 h.third.2 hk
    exact valid_diff h.second.1 h.second.2 hk
  cases b <;> simp [Reserve.Coherent,labelTest,site,draw,tint,h.different,Ne.symm h.different]

theorem pair_from_labels {b : Bool} (h : Aligned a c x y) (ha : site b a ∈ U)
    (hc : site b c ∈ U) (ht : labelTest b a x y ⊆ U) :
    ∃ e e' : PathIn U,
      reflectPair (part (site b a)) e.val e'.val ∧ focus (part (site b a)) e.val = site b a ∧
      focus (part (site b a)) e'.val = site b c ∧ short e.val ∧ short e'.val ∧
      (if b then e.val.1 else e.val.2.1) = x := by
  have hs := h.sum
  have h1 : distLabel c y = distLabel a x := by unfold distLabel;omega
  have h2 : distLabel x c = distLabel a y := by unfold distLabel;omega
  have h3 := dist_symm x a
  have h4 := dist_symm y x
  have hx : site (!b) x ∈ U := ht (by simp [labelTest])
  have hy : pos y ∈ U := ht (by simp [labelTest])
  have hd : diff (distLabel a x) ∈ U := ht (by simp [labelTest])
  cases b
  · have he : diff (distLabel x y) ∈ U := ht (by simp [labelTest])
    obtain ⟨e,hu⟩ := make_path (a:=a) (x:=x) ha hx hy hd he h.second.1 h.ne₁
    obtain ⟨e',hv⟩ := make_path (a:=c) (y:=x) hc hy hx (h1.symm ▸ hd) (h4.symm ▸ he)
      (by rw [h4];exact h.second.1) (by rw [h1,h4];exact h.ne₁)
    refine ⟨e,e',?_⟩
    rw [hu,hv]
    refine ⟨?_,rfl,rfl,⟨h.first,h.second⟩,?_,rfl⟩
    · exact ⟨hs,rfl,rfl⟩
    simp only [short,h1,h4]
    exact ⟨h.first,h.second⟩
  have he : diff (distLabel a y) ∈ U := ht (by simp [labelTest])
  obtain ⟨e,hu⟩ := make_path (a:=x) (x:=a) hx ha hy (h3.symm ▸ hd) he h.third.1
    (by rw [h3];exact h.ne₂)
  obtain ⟨e',hv⟩ := make_path (a:=x) (x:=c) hx hc hy (h2.symm ▸ he) (h1.symm ▸ hd)
    (by rw [h1];exact h.first.1) (by rw [h1,h2];exact Ne.symm h.ne₂)
  refine ⟨e,e',?_⟩
  rw [hu,hv]
  refine ⟨?_,rfl,rfl,?_,?_,rfl⟩
  · exact ⟨rfl,rfl,hs.symm⟩
  · simp only [short,h3];exact ⟨h.first,h.third⟩
  simp only [short,h1,h2];exact ⟨h.third,h.first⟩

end RandomTree.Supply
