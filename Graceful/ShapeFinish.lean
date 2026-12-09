import Graceful.ShapeBudget

/-! Match whole components, assign the unused parent labels and order
the residual forest. The greedy parameter k is independent of t. -/
noncomputable section
namespace RandomTree.Shapes
open Finset Function SimpleGraph Prune Prune.Periodic Supply Supply.Box Screen Placement Colour Filter
open scoped Classical Topology
variable {m k t r b d n : ℕ} {G : SimpleGraph (V m)} {z : V m}
    {Λ : Layout G z k r b b (m+1) t} {W : FixedPart Λ n}
    {q δ ξ : ℝ} {p : Law Hue} {x : Index m → Hue}
    {E J : Type} [Fintype E] [Fintype J] {C : Catalogue Λ E} {F : First C p d J}
    {B : Finset E} {M : Matched Λ d x}

def whole (G : SimpleGraph (V m)) (A S : Finset (V m)) :=
  ∀ i ∈ S, i ∈ A → ∀ v ∈ A, G.Adj v i → v ∈ S

theorem whole_parts (U : Pieces W) (a : U.Tok) :
    whole G Λ.forest.A (U.vertices a) := by
  rintro i hi h v hv ha
  rcases a with a|a
  · obtain ⟨j,hj,hu⟩ := U.forest.cover _ hv
    by_cases he : j = a.val
    · subst j;exact hu
    exact ((U.forest.sep j hj _ a.property he v hu i hi).2 ha).elim
  exact (Λ.star_far i h _ (aux_site a) ((U.near a hi).mono (by decide))).elim

theorem whole_chosen (g : Chosen W F B M) (hw : ∀ e, whole G Λ.forest.A (C.X e).A) :
    whole G Λ.forest.A M.A := by
  rw [g.vertices_eq]
  intro i hi hi' v hv he
  rcases mem_union.mp hi with h|h
  · exact (W.apart _ h _ (mem_union_left _ hi') (Near.refl _)).elim
  obtain ⟨e,he',h'⟩ := mem_biUnion.mp h
  exact mem_union_right _ (mem_biUnion.mpr ⟨e,he',hw e i h' hi' v hv he⟩)

theorem next_order (ht : G.IsTree) (hk : 10 ≤ k) (h : Control Λ)
    {Y : Finset (V m)} (hc : whole G Λ.forest.A Y)
    (hY : Y ⊆ Λ.first.A ∪ Λ.forest.A ∪ zone G 2 (Λ.sites.parents ∪ Λ.sites.stars)) :
    Orderable G Y Λ.cut.C k := by
  apply order ht z (Z:=Λ.first.A) (by rw [Λ.first.count];omega)
  intro v hv hv' hd
  have hh : ∃ a, ∀ i ∈ Y, i ∈ Λ.forest.A → G.Adj v i → i = a := by
    by_cases hs : v ∈ Λ.forest.A
    · refine ⟨v,?_⟩
      intro i hi hi' he
      exact (hv' (hc i hi hi' v hs he)).elim
    obtain ⟨a,ha⟩ := h.border v hv hs hd
    exact ⟨a,fun i _ => ha i⟩
  obtain ⟨a,ha⟩ := hh
  refine ⟨a,?_⟩
  intro i hi he
  rcases mem_union.mp (hY hi) with h'|h'
  · exact (mem_union.mp h').imp id (fun hi' => ha i hi hi' he)
  obtain ⟨j,hj,hh⟩ := in_zone.mp h'
  exact (not_lt_of_ge (Λ.sites.separated.bounded j hj v
    ((hh.append he.symm).mono (by decide))) hd).elim

def Ready (k : ℕ) (p : Law Hue) (q ξ δ : ℝ) (x : Index m → Hue) :=
  Exact ξ (tol q) x ∧ rich p k x ∧
  (Reserve.Good p q 1 x ∧ SpareDraw p (δ*((m+1:ℕ):ℝ)) x)

theorem ready_limit (k : ℕ) (hq : 0 < q) (hp : 3*q < 1) (ht : q < 1/100)
    (hx : 0 < ξ) (hx' : ξ < tol q) (hd : 0 < δ) :
    let P := law q hq hp.le
    Tendsto (fun m => prob (product fun _ : Index m => P)
      (fun x => ¬Ready k P q ξ δ x)) atTop (𝓝 0) := by
  let P := law q hq hp.le
  have hc : ∀ i, q ≤ P.mass i := law_lower hq hp ht
  have hn : Tendsto (fun m : ℕ => m+1) atTop atTop := tendsto_atTop.2 fun b => by
    filter_upwards [eventually_ge_atTop b] with m hm;omega
  have hr := (rich_limit (hq.trans_le (hc 1)) k).comp hn
  have hu := (joint_limit hq hc zero_lt_one hd).comp hn
  have hh := (tiling_limit hq hp ht hx hx').add (hr.add hu)
  rw [zero_add,zero_add] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) hh
  · filter_upwards with m
    unfold prob mean
    exact sum_nonneg fun x _ => mul_nonneg (Law.pos _ _) (by dsimp only;split <;> norm_num)
  filter_upwards with m
  let Bad := fun x : Index m → Hue =>
    ¬rich P k x ∨ ¬(Reserve.Good P q 1 x ∧ SpareDraw P (δ*((m+1:ℕ):ℝ)) x)
  refine (prob_split _ _ _ Bad ?_).trans (add_le_add le_rfl (prob_split _ _ _ _ (fun _ h => h)))
  intro x h
  by_cases hb : Bad x
  · exact .inr hb
  unfold Bad at hb
  push_neg at hb
  exact Or.inl (fun he => h ⟨he,hb⟩)

end RandomTree.Shapes
