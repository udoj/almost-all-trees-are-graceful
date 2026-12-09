import Graceful.PoolCount

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

variable {i : ↥U} {d : ℕ}
theorem within_domain (hs : U ⊆ Screen.domain (m+1) K) (hi : i.val = diff d) :
    1 ≤ d ∧ d ≤ m-K := by
  have hh := hs i.property
  rw [hi] at hh
  simpa [Screen.domain] using hh

theorem Size.byDiff (a : Size m K q ξ p) (ha : ManyArms U q) (hp : ManyPairs U K q)
    (hs : U ⊆ Screen.domain (m+1) K) (hi : i.val = diff d) :
    density q*((m-d:ℕ):ℝ)*m ≤ ((family U i).card:ℝ) := by
  obtain ⟨hd,hu⟩ := within_domain hs hi
  let T := fun t => (arms U false (lab m t)).erase d
  have hq := a.positive
  have ht := pair_count (family U i) (Supply.pairs U d) T (fun e => e.val.2.1.val)
    (fun e => distLabel e.val.1 e.val.2.1) (hp d hd hu) (b:=q^2*m/100)
    (by positivity) (fun j _ => a.remaining ha false (lab m j) d)
  have h : q^2*((m-d:ℕ):ℝ)/50*(q^2*m/100) ≤ ((family U i).card:ℝ) := by
    apply ht
    intro t h1 j h2
    obtain ⟨hm,hf⟩ := mem_filter.mp h1
    obtain ⟨hne,hj⟩ := mem_erase.mp h2
    obtain ⟨haU,hdu,hei,hsi⟩ := arms_spec a.N hj
    have he := (dist_symm _ _).trans hei
    have ht' := (mem_Ico.mp hm).2
    have hx := lab_val (show t ≤ m by omega)
    have hy := lab_val (show t+d ≤ m by omega)
    have hxy : distLabel (lab m t) (lab m (t+d)) = d := by
      unfold distLabel; rw [hx,hy]; omega
    have hdi : diff d ∈ U := hi ▸ i.property
    obtain ⟨e,he'⟩ := make_path (a:=move (lab m t) j) haU
      (x:=lab m t) (y:=lab m (t+d)) (hf (by simp [ends])) (hf (by simp [ends]))
      (by rw [he]; exact hdu) (by rw [hxy]; exact hdi) (by rw [hxy]; exact hd)
      (by rw [he,hxy]; exact hne)
    refine ⟨e,mem_filter.mpr ⟨mem_univ _,?_⟩,by dsimp only;rw [he'];exact hx,
      by dsimp only;rw [he'];exact he⟩
    rw [he',hi]
    simp only [specified,he,hx,hy]
    exact ⟨hm,trivial,trivial,hsi⟩
  unfold density
  linarith only [h,show 0 ≤ q^4*((m-d:ℕ):ℝ)*m by positivity]

def width (m : ℕ) : Slot (m+1) → ℕ
  | diff d => m-d
  | _ => m

theorem Size.pool_size (a : Size m K q ξ p) (ha : ManyArms U q) (hp : ManyPairs U K q)
    (hs : U ⊆ Screen.domain (m+1) K) (i : ↥U) :
    density q*(width m i.val)*m ≤ ((family U i).card:ℝ) := by
  cases hi : i.val with
  | parent x => exact a.byLabel ha i false x hi
  | pos x => exact a.byLabel ha i true x hi
  | diff d => exact a.byDiff ha hp hs hi

theorem width_small (h : i ∈ regular U) : m ≤ 10 * width m i.val := by
  have hn := (mem_filter.mp h).2
  cases hi : i.val <;> rw [hi] at hn <;> simp only [largeDiff,width] at hn ⊢ <;> omega

theorem width_large (a : Size m K q ξ p) (hs : U ⊆ Screen.domain (m+1) K) (i : ↥U) :
    K ≤ width m i.val := by
  have hh := a.upper
  cases hi : i.val with
  | parent x => simp only [width];omega
  | pos x => simp only [width];omega
  | diff d => have := within_domain hs hi; simp only [width];omega

end RandomTree.Supply
