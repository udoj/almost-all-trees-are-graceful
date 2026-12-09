import Graceful.BoxAtoms

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
variable {G : SimpleGraph (V m)} {S : Finset (V m)} {u v : Role m}
    {P : V m → Law (V m)} {a : ℝ}

theorem yes {P : Prop} (h : P) : mark P = 1 := if_pos h
theorem no {P : Prop} (h : ¬ P) : mark P = 0 := if_neg h

theorem Spread.invalid (h : Spread P a) (G : SimpleGraph (V m)) (S : Finset (V m)) :
    mean (product P) (fun f => mark (¬Prune.Valid G S f)) ≤
      ((slotsOf G S).card:ℝ)^2 * (2*a) := by
  let T := slotsOf G S
  let c (u v : Role m) (f : Map m) := mark (u ≠ v ∧ num f u = num f v)
  have hh (f : Map m) : mark (¬Prune.Valid G S f) ≤ ∑ u ∈ T, ∑ v ∈ T, c u v f := by
    have nn (u) : 0 ≤ ∑ v ∈ T, c u v f := sum_nonneg fun _ _ => mark_nn _
    by_cases hv : Prune.Valid G S f
    · rw [no (not_not.mpr hv)];exact sum_nonneg fun u _ => nn u
    rw [yes hv]
    have he : ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ num f u = num f v := by
      by_contra! he
      apply hv
      constructor
      · intro i hi l hl hi'
        by_contra hn
        exact he (.inl i) (inl_mem_disjSum.mpr hi) (.inl l) (inl_mem_disjSum.mpr hl)
          (by simpa using hn) (congrArg Fin.val hi')
      intro e he' l hl h₁
      by_contra hn
      exact he (.inr e) (inr_mem_disjSum.mpr he') (.inr l) (inr_mem_disjSum.mpr hl)
        (by simpa using hn) h₁
    obtain ⟨u,hu,v,hv',hc⟩ := he
    exact mark_sum _ _ (fun i _ => nn i) ⟨u,hu,mark_sum _ _ (fun _ _ => mark_nn _)
      ⟨v,hv',(yes hc).ge⟩⟩
  have h' (u) (hu : u ∈ T) (v) (hv : v ∈ T) :
      mean (product P) (c u v) ≤ 2*a := by
    by_cases hn : u = v
    · simp [hn,c,mark,constant,h.positive]
    simpa only [c,hn,ne_eq,not_false_eq_true,true_and] using h.collision hu hv hn
  apply (Colour.mono _ hh).trans
  simp only [expect_sum]
  have hb := sum_le_sum (s:=T) fun u hu => sum_le_sum (s:=T) fun v hv => h' u hu v hv
  simpa only [sum_const,nsmul_eq_mul,← mul_assoc,← sq] using hb

def occurs (G : SimpleGraph (V m)) (S : Finset (V m)) (x : Index m) (f : Map m) :=
  ∃ u ∈ slotsOf G S, key f u = x

theorem Spread.occurs (h : Spread P a) (G : SimpleGraph (V m)) (S : Finset (V m)) (x : Index m) :
    mean (product P) (fun f => mark (Box.occurs G S x f)) ≤ (slotsOf G S).card * (2*a) := by
  apply le_trans (Colour.mono _ fun f => mark_exists (slotsOf G S) (fun u => key f u = x))
  rw [expect_sum]
  have hh (u) (hu : u ∈ slotsOf G S) :
      mean (product P) (fun f => mark (key f u = x)) ≤ 2*a :=
    le_trans (Colour.mono _ fun f => mark_mono fun he =>
      (key_num f u).symm.trans (congrArg (fun z : Index m => z.2.val) he)) (h.atom hu x.2.val)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hh

theorem Spread.both (h : Spread P a) (G : SimpleGraph (V m)) (S : Finset (V m))
    {x y : Index m} (hn : x ≠ y) :
    mean (product P) (fun f => mark (Box.occurs G S x f ∧ Box.occurs G S y f)) ≤
      ((slotsOf G S).card:ℝ)^2 * (2*a)^2 := by
  let T := slotsOf G S
  let c (u v : Role m) (f : Map m) := mark (key f u = x ∧ key f v = y)
  have hh (f : Map m) : mark (Box.occurs G S x f ∧ Box.occurs G S y f) ≤
      ∑ u ∈ T, ∑ v ∈ T, c u v f := by
    have nn (u) : 0 ≤ ∑ v ∈ T, c u v f := sum_nonneg fun _ _ => mark_nn _
    by_cases he : Box.occurs G S x f ∧ Box.occurs G S y f
    · rw [yes he]
      obtain ⟨⟨u,hu,hx⟩,⟨v,hv,hy⟩⟩ := he
      exact mark_sum _ _ (fun i _ => nn i) ⟨u,hu,mark_sum _ _ (fun _ _ => mark_nn _)
        ⟨v,hv,(yes ⟨hx,hy⟩).ge⟩⟩
    rw [no he];exact sum_nonneg fun i _ => nn i
  have h' (u) (hu : u ∈ T) (v) (hv : v ∈ T) :
      mean (product P) (c u v) ≤ (2*a)^2 := by
    by_cases huv : u = v
    · have h0 : c u v = fun _ => 0 := funext fun f => no fun he =>
        hn (he.1.symm.trans (huv.symm ▸ he.2))
      rw [h0,constant]; exact sq_nonneg _
    refine le_trans (Colour.mono _ ?_) (h.joint hu hv huv x.2.val y.2.val)
    intro f
    apply mark_mono
    rintro ⟨hx,hy⟩
    rw [← key_num f u,← key_num f v,hx,hy]
    exact ⟨rfl,rfl⟩
  apply (Colour.mono _ hh).trans
  simp only [expect_sum]
  have hb := sum_le_sum (s:=T) fun u hu => sum_le_sum (s:=T) fun v hv => h' u hu v hv
  simpa only [sum_const,nsmul_eq_mul,← mul_assoc,← sq] using hb

end RandomTree.Supply.Box
