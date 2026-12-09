import TwoDensities

noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Filter
open scoped Classical Topology
variable {n k d s a t : ℕ} {G : SimpleGraph (Fin n)} {z : Fin n}

private theorem keep_counts (k s d t : ℕ) (hd : 0 < d) (hs : 1 ≤ s) (hsd : s ≤ d)
    (hm : 4*d*volume k ≤ t) (h4 : 4 ≤ t)
    (place : ∀ n ≥ t, ∀ (G : SimpleGraph (Fin n)) (z : Fin n), G.IsTree → Fork G z →
      (∃ (W : Finset (Fin n)) (D : Sites G z k (n/s) (n/d)),
        Shapes.Region G z W (4*d) k ∧ n-W.card ≤ n/d ∧ D.parents ⊆ W) → CoversFrom G z n)
    (n : ℕ) (G : SimpleGraph (Fin n)) (z : Fin n) (ht : G.IsTree)
    (hp : t ≤ (selected (support G z)).card) (hq : t ≤ (selected (tall G z)).card)
    (hb : (affected G k).card*(4*d) ≤ t) (hpop : (4*volume k)*(n/s) ≤ t) :
    CoversFrom G z n := by
  induction n with
  | zero => exact Fin.elim0 z
  | succ n ih =>
    have hh : t ≤ n+1 := hq.trans (by simpa using card_le_univ (selected (tall G z)))
    by_cases h : Fork G z
    · exact place _ hh G z ht h
        (population ht z hd hs hsd (hm.trans hh) (hb.trans hh) hp hq hpop)
    obtain ⟨l,v,hl,ha,hz,hz'⟩ := leaf_at_root ht h (by omega : 2 ≤ (selected (tall G z)).card)
    obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq ha.ne.symm
    have hsmall := ih (remove G l) u (tree_remove ht hl ha)
      (hp.trans (support_remove ht (by omega) hl ha hz)) (hq.trans (tall_remove hl ha hz'))
      ((Nat.mul_le_mul_right _ (affected_remove G l k)).trans hb)
      ((Nat.mul_le_mul_left _ (Nat.div_le_div_right (Nat.le_succ n))).trans hpop)
    exact hz.elim (fun e => e.symm ▸ (lift ha hsmall).2)
      (fun e => e.symm ▸ (lift ha hsmall).1)

private theorem start_counts (k : ℕ) (z : Fin n)
    (hp : 2*t ≤ (attachments G).card) (hq : t ≤ (branchCentres G).card)
    (hb : (affected G k).card * (4*d) ≤ t) (hm : 4*d*volume k ≤ t) (hd : 0 < d) :
    t ≤ (selected (support G z)).card ∧ t ≤ (selected (tall G z)).card := by
  let U := univ \ affected G k
  let B := U ∩ zone G 12 {z}
  have hc : B.card ≤ volume k := (clear_set G k).near_root z
  have hi : attachments G ⊆ selected (support G z) ∪ B ∪ affected G k := by
    intro v hv
    by_cases ha : v ∈ affected G k
    · exact mem_union_right _ ha
    refine mem_union_left _ (mem_union.mpr ?_)
    by_cases he : Near G 12 z v
    · exact .inr (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ha⟩,
        in_zone.mpr ⟨z,mem_singleton_self _,he⟩⟩)
    obtain ⟨x,y,hx,hy,hne,dx,dy⟩ := mem_selected.mp hv
    refine .inl (mem_selected.mpr ⟨x,y,hx,hy,hne,dx,dy,?_,?_⟩)
    · rintro rfl
      exact he (((Near.refl (i:=0) x).append hx.symm).mono (by decide))
    rintro rfl
    exact he ((((Near.refl (i:=0) y).append hy.symm).append hx.symm).mono (by decide))
  have hcard := (card_le_card hi).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have h1 := Nat.mul_le_mul_left (affected G k).card (show 4 ≤ 4*d by omega)
  have h2 := Nat.mul_le_mul_right (volume k) (show 4 ≤ 4*d by omega)
  refine ⟨by omega,hq.trans (card_le_card ?_)⟩
  exact fun i hi' => mem_selected.mpr (Or.inl (mem_selected.mp hi'))

/-- Two local densities suffice. The same bound holds with a small
exceptional set of vertices near vertices of unbounded degree. -/
theorem two_densities (k a : ℕ) (hk : 10 ≤ k) (ha : 1 ≤ a) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.IsTree →
      n ≤ a*(attachments G).card → n ≤ a*(branchCentres G).card →
      D*(affected G k).card ≤ n → AllZeros G := by
  let s := (4*volume k)*(4*a) + 101
  have hs : 100 < s := by unfold s;omega
  obtain ⟨d,hd,hm⟩ := Unrooted.Matching.placement k hk s hs
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (hm (4*d))
  let D := (2*a)*(4*d)
  have hd' : 0 < d := by omega
  refine ⟨D,by unfold D; exact Nat.one_le_iff_ne_zero.mpr (by positivity),?_⟩
  filter_upwards [eventually_ge_atTop ((n₀+4*d*volume k+4)*(2*a))] with n hn
  intro G ht hp hq hb
  let t := n/(2*a)
  have ht' : n₀+4*d*volume k+4 ≤ t := (Nat.le_div_iff_mul_le (by omega : 0 < 2*a)).mpr hn
  have hh : 2*t ≤ (attachments G).card ∧ 2*t ≤ (branchCentres G).card := by
    have hu : a*(2*t) ≤ n := by rw [← mul_assoc,mul_comm a 2];exact Nat.mul_div_le _ _
    exact ⟨Nat.le_of_mul_le_mul_left (hu.trans hp) ha,Nat.le_of_mul_le_mul_left (hu.trans hq) ha⟩
  have hbad : (affected G k).card*(4*d) ≤ t := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*a)).2
    unfold D at hb
    convert hb using 1
    ring
  have hpop : (4*volume k)*(n/s) ≤ t := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*a)).2
    rw [mul_right_comm]
    have hu : 4*volume k*(2*a) ≤ s := by
      unfold s
      exact (Nat.mul_le_mul_left _ (show 2*a ≤ 4*a by omega)).trans (Nat.le_add_right ..)
    exact (Nat.mul_le_mul_right _ hu).trans (Nat.mul_div_le _ _)
  rw [covers_iff]
  intro z
  obtain ⟨h1,h2⟩ := start_counts k z hh.1 (by omega : t ≤ (branchCentres G).card)
    hbad (by omega) hd'
  exact keep_counts k s d t hd' (by omega) hd (by omega) (by omega)
    (fun m hm' => h₀ m (by omega)) n G z ht h1 h2 hbad hpop

end RandomTree.Prune
