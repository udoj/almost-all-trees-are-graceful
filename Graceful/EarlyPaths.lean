import Graceful.PairDraw
import Graceful.Absorption

/-! Two batches of disjoint paths. Only the first batch spends pairs near
the ends. Its size, rather than the size of both batches, controls the
number of pairs which must survive for each exceptional difference. -/
noncomputable section
namespace RandomTree.Prune.Periodic
open Finset Function SimpleGraph Placement Colour Slot Reserve Filter
open scoped Classical Topology
variable {N n : ℕ} {q δ β : ℝ} {P : Law Hue} {y : Draw N → Hue}
    {z : Fin N} {G : SimpleGraph (Fin N)} {H : Start G z} {Q : Finset (Fin N)}
    {S D T U F : Finset (Slot N)}

theorem joint_limit (hq : 0 < q) (hp : ∀ i, q ≤ P.mass i) (hb : 0 < β) (hd : 0 < δ) :
    Tendsto (fun n : ℕ => prob (product fun _ : Draw n => P)
      (fun y => ¬ (Good P q β y ∧ SpareDraw P (δ*n) y))) atTop (𝓝 0) := by
  have ht := (good_limit hq hp hb).add (spare_limit P hd)
  rw [zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) ht
  · filter_upwards with n
    unfold prob Colour.mean
    apply sum_nonneg
    intro x _
    exact mul_nonneg (Law.pos _ _) (by dsimp only;split <;> norm_num)
  filter_upwards with n
  exact prob_split _ _ _ _ (fun _ h => not_and_or.mp h)

theorem pack_targets (hd : Disjoint T F)
    (h : ∀ B : Finset (Slot N), B.card < 4*T.card → ∀ i ∈ T,
      ∃ Z ⊆ F \ B, Z.card = 4 ∧ Tiled (unitSlot i + bag Z)) :
    ∃ B ⊆ F, B.card = 4*T.card ∧ Tiled (bag (T ∪ B)) := by
  obtain ⟨B,hb,hc,ht⟩ := spend T unitSlot (H:=0) (empty_subset F)
    (by simpa [bag] using (Tiled.empty (N:=N))) 4 (by decide)
    (fun C _ hc => h C (by simpa using hc))
  refine ⟨B,hb,by simpa using hc,?_⟩
  rw [bag_of_disjoint (hd.mono_right hb)]
  simpa [bag] using ht

def Middle (hn : 0 < N) (y : Draw N → Hue) (i : Slot N) :=
  available hn y i ∧ eligible i

def Extra (hn : 0 < N) (y : Draw N → Hue) (i : Slot N) :=
  Middle hn y i ∨ ∃ x, i = pos x ∧ y (false,x) = 1

def Targets (P : Law Hue) (δ : ℝ) (n : ℕ) (T : Finset (Slot N)) :=
  ∀ i ∈ T, ∃ k : ℕ, i = diff (N-1-k) ∧ 2000 ≤ k ∧ 4+28*n ≤ k ∧ 10*k ≤ N-1 ∧
    2*((4*T.card:ℕ):ℝ) + δ ≤ (P.mass 1)^2*((k/840:ℕ):ℝ)

def EndsKept (W : Prefix H Q n) (T S : Finset (Slot N)) (y : Draw N → Hue) :=
  ∀ k, diff (N-1-k) ∈ T → 2000 ≤ k → 4+28*n ≤ k → 10*k ≤ N-1 →
    ∀ s (x : Fin N), 9*k ≤ 20*offsetAt s x → 20*offsetAt s x ≤ 11*k →
      x ∉ W.X.pos → y (false,x) = 1 → pos x ∈ S

theorem pack_high (W : Prefix H Q n) (hm : 128*n+100 ≤ N) (hn : 0 < N)
    (hy : routes q y) (hd : SpareDraw P δ y) (hT : Targets P δ n T)
    (hsize : D.card + 4*T.card ≤ allowance q N)
    (hkeep : ∀ i, Middle hn y i → i ∉ D → i ∈ S)
    (hend : EndsKept W T S y) :
    ∃ B ⊆ S.filter (Extra hn y), B.card = 4*T.card ∧ Tiled (bag (T ∪ B)) := by
  obtain ⟨p,hp⟩ := supported W hm
  apply pack_targets
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨k,rfl,_,_,hk,_⟩ := hT i hi
    rcases (mem_filter.mp hj).2 with ⟨_,he⟩|⟨x,he,_⟩
    · change Ordinary N (N-1-k) at he
      unfold Ordinary at he
      omega
    cases he
  intro B hb i hi
  obtain ⟨k,rfl,h₀,h₁,h₂,h₃⟩ := hT i hi
  have h₄ : (B.card:ℝ) ≤ ((4*T.card:ℕ):ℝ) := by exact_mod_cast hb.le
  obtain ⟨x,u,hx,hu,hxu,hx',hu',hxB,huB⟩ := hd p k h₀ h₂ B (by linarith only [h₄,h₃])
  have hj : x ≠ u := by rintro rfl;simp [distLabel] at hxu;omega
  have hf (s) (v : Fin N) (hv : FreeAt p s k v) (hc : y (false,v) = 1)
      (hb' : pos v ∉ B) : pos v ∈ S.filter (Extra hn y) \ B := by
    have hv' := hend k hi h₀ h₁ h₂ s v hv.1 hv.2.1 (hp k h₀ h₁ h₂ s v hv) hc
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv',Or.inr ⟨v,rfl,hc⟩⟩,hb'⟩
  have hc := card_union_le D B
  obtain ⟨_,⟨a,e,hoe,hae,rfl⟩,hz⟩ := hy hn (.inr x) (D ∪ B) (by omega)
  have hh (i) (h : i ∈ ({parent a,diff e} : Finset (Slot N))) (he : eligible i) :
      i ∈ S.filter (Extra hn y) \ B := by
    obtain ⟨ha,hne⟩ := hz i h
    rw [mem_union,not_or] at hne
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hkeep i ⟨ha,he⟩ hne.1,Or.inl ⟨ha,he⟩⟩,hne.2⟩
  refine ⟨{parent a,pos x,pos u,diff e},?_,by simp [hj],?_⟩
  · simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hh _ (mem_insert_self _ _) trivial,hf false x hx hx' hxB,hf true u hu hu' huB,
      hh _ (mem_insert_of_mem (mem_singleton_self _)) hoe⟩
  have ht := Tiled.path a x u
  rw [pathBag,hae,hxu] at ht
  simp [bag,hj]
  convert ht using 1
  ac_rfl

theorem pack_positions (hn : 0 < N) (hy : routes q y)
    (hu : ∀ i ∈ U, ∃ x, i = pos x ∧ y (false,x) ≠ 1)
    (hsize : D.card + 4*U.card ≤ allowance q N)
    (hkeep : ∀ i, Middle hn y i → i ∉ D → i ∈ S) :
    ∃ B ⊆ S.filter (Middle hn y), B.card = 4*U.card ∧ Tiled (bag (U ∪ B)) := by
  apply pack_targets
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,rfl,hx⟩ := hu i hi
    exact hx (mem_filter.mp hj).2.1.2
  intro B hb i hi
  obtain ⟨x,rfl,_⟩ := hu i hi
  have hc := card_union_le D B
  obtain ⟨Z,⟨hZ,ht,he⟩,hz⟩ := hy hn (.inl (true,x)) (D ∪ B) (by omega)
  refine ⟨Z,?_,hZ,ht⟩
  intro i hi
  obtain ⟨ha,hne⟩ := hz i hi
  rw [mem_union,not_or] at hne
  have hh : Middle hn y i := ⟨ha,he i hi⟩
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hkeep i hh hne.1,hh⟩,hne.2⟩

end RandomTree.Prune.Periodic
