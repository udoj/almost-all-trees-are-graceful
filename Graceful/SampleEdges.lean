import Graceful.Diagonal

noncomputable section
namespace RandomTree.Joint
open Finset Function Screen Placement Slot
open scoped Classical
variable {K M i w j : ℕ} {e : ℝ} {t o : Bool}

open Shear
variable {d u : ℕ} (a : Params K M e)
include a

theorem Params.edges_value (s : Sample K M e t i w j) (hd : u+d = M) (o : Bool) :
    edges d (path K M i w j o) = hit w u + hit i u := by
  have v := a.valid s
  have hw := v.wi
  have hi := v.ii
  unfold edges
  rw [(v.dists o).1,(v.dists o).2]
  simp only [hit,show M-w = d ↔ w = u by omega,show M-i = d ↔ i = u by omega]

theorem Params.edges_avg (hi : weight M e t i ≠ 0) (hd : u+d = M) :
    avg (block K e t i) (fun w => slice K M e t i w (edges d)) =
    prob (block K e t i) u + hit i u - (2*hit i u)*prob (block K e t i) u := by
  have h (w : ℕ) (hw : w ∈ block K e t i) :
      slice K M e t i w (edges d) = hit w u + hit i u - (2*hit i u)*hit w u := by
    rw [slice]
    split
    next he =>
      subst w
      unfold hit
      split <;> norm_num
    next he =>
      have hz : avg (window K e t i) (fun j => twins K M i w j (edges d)) = hit w u + hit i u := by
        refine (avg_congr (g:=fun _ => hit w u + hit i u) ?_).trans (avg_const (a.win t i).1 _)
        intro j hj
        have hs : Sample K M e t i w j := ⟨hi,hw,hj⟩
        rw [twins,a.edges_value hs hd,a.edges_value hs hd]
        ring
      rw [hz]
      by_cases hu : i = u
      · simp [hit,hu,show w ≠ u by omega]
      simp [hit,hu]
  rw [avg_congr h,avg_sub,avg_add,avg_const (a.block_estimate t i).1,avg_mul]
  rfl

def deposit (K M : ℕ) (e : ℝ) (t : Bool) (u : ℕ) :=
  let b := start (width K e) u
  blockMean b (width K e b) (1-shift e t) (weight M e t)

theorem Params.first_edge (t : Bool) (u : ℕ) :
    ∑ i ∈ range M, weight M e t i * prob (block K e t i) u = deposit K M e t u := by
  let b := start (width K e) u
  let l := width K e b
  let S := preimageBlock b l (1-shift e t)
  have hp : 0 < 1-shift e t := by linarith only [(a.shift_range t).2]
  have h (i : ℕ) : u ∈ block K e t i ↔ i ∈ S := by
    rw [block,in_tile a.width_pos]
    have he : i ∈ S ↔ baseIndex e t i ∈ tile (width K e) u :=
      (mem_preimage hp).trans mem_Ico.symm
    rw [he,in_tile a.width_pos,eq_comm]
  have hp' (i : ℕ) : weight M e t i * prob (block K e t i) u =
      if i ∈ S then weight M e t i/l else 0 := by
    rw [prob_eq]
    by_cases hh : u ∈ block K e t i
    · rw [if_pos hh,if_pos ((h i).mp hh),block,tile_card,← (in_tile a.width_pos).mp hh]
      simp [l,b,div_eq_mul_inv]
    rw [if_neg hh,if_neg (mt (h i).mpr hh),zero_div,mul_zero]
  simp only [hp']
  rw [← sum_filter,← summed_div]
  unfold deposit blockMean
  dsimp only
  congr 1
  apply sum_subset
  · exact fun i hi => (mem_filter.mp hi).2
  intro i hi hn
  exact Classical.byContradiction (fun hne => hn (mem_filter.mpr ⟨mem_range.mpr (a.active hne),hi⟩))

theorem Params.part_edges (t : Bool) (hd : u+d = M) (hu : u < M) :
    part K M e t (edges d) =
      deposit K M e t u + weight M e t u - 2*weight M e t u*prob (block K e t u) u := by
  have h (i : ℕ) : weight M e t i * avg (block K e t i) (fun w => slice K M e t i w (edges d)) =
      weight M e t i * prob (block K e t i) u +
        (if i = u then weight M e t i - 2*weight M e t i*prob (block K e t i) u else 0) := by
    by_cases hi : weight M e t i = 0
    · simp [hi]
    rw [a.edges_avg hi hd,hit]
    split <;> ring
  simp only [part,h,sum_add_distrib,a.first_edge,sum_ite_eq',if_pos (mem_range.mpr hu)]
  ring

end RandomTree.Joint

