import Graceful.CommonLists

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

open Real

def demands (K : ℕ) (q : ℝ) (U : Slots m) :=
  (ManyArms U q ∧ ManyPairs U K q) ∧ q*m/2 ≤ (profile U 0:ℝ) ∧
  Plenty U (count m q) ∧ labelLinks U (count m q) ∧
  diffLinks U (count m q) ∧ bridges U (count m q)

def tests (m : ℕ) := (2*(m+1)*1+(m+1)*1) +
  (1+(3*1+(2*((m+1)*(m+1))*1+((m+1)*(m+1)*1+(m+1)*(m+1)*1))))

variable (a : Size m K q ξ p)
include a

theorem Size.all_tests : Risk (m:=m) p K q ξ (tests m) (demands K q) :=
  a.choices.both (a.parents.both (a.centres.both (a.labels.both (a.differences.both a.bridges))))

theorem Size.edited {x : Index m → Hue}
    (h : Allowed K q (accuracy q) (Screen.domain (m+1) K) U x) (hg : demands K q U) :
    Nonempty (Edited x K q (density5 q) (accuracy q) ξ (Screen.domain (m+1) K) U) := by
  obtain ⟨hs,hn,y,D,hy,he,hd⟩ := h
  obtain ⟨⟨ha,hp⟩,hnp,hc,hl,hu,hb⟩ := hg
  let k := count m q
  have hh (j) : k ≤ (Supply.centres U j).card := (Nat.le_add_right k 8).trans (hc j)
  choose T ht hsize using fun j => exists_subset_card_eq (hh j)
  have h0 : ((m+1:ℕ):ℝ)-1 = m := by push_cast;ring
  have h1 : density5 q*(((m+1:ℕ):ℝ)-1) ≤ (k:ℝ) := by rw [h0]; exact Nat.le_ceil _
  refine ⟨⟨hn,hs,y,D,hy,he,hd,regular U,?_,a.pools hs ha hp,?_,?_,le_rfl,?_,
    T,k,k,k,h1,h1,h1,hsize,?_⟩⟩
  · intro i hi
    by_contra hn'
    exact hi (mem_filter.mpr ⟨mem_univ _,hn'⟩)
  · rw [h0];exact le_rfl
  · rw [h0];exact le_rfl
  · rw [h0];exact hnp
  exact fun i hi _ hmem => all_common hl hc hu hb hi hs (ht (side U i) hmem)

theorem Size.failure (he : K = cutoff (m+1) ξ) :
    prob (product fun _ : Draw (m+1) => p) (fun x => ¬ListsAt (m+1) q ξ x)
      ≤ 80*(m:ℝ)^2*exp (-(rate q ξ*m)) := by
  have hcount : (tests m:ℝ) ≤ 40*(m:ℝ)^2 := by
    have hh : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by have := a.N;omega)
    unfold tests
    push_cast
    nlinarith
  refine le_trans ?_ (le_trans a.all_tests ?_)
  · apply prob_le
    intro x hx
    by_contra hh
    apply hx
    unfold ListsAt
    rw [← he]
    exact fun V hv => a.edited hv (Classical.byContradiction fun hv' => hh ⟨V,hv,hv'⟩)
  refine le_trans (mul_le_mul_of_nonneg_right hcount (by positivity)) ?_
  exact le_of_eq (by ring)

end RandomTree.Supply
