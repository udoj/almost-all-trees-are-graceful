import Graceful.ComponentCover

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}
variable {G : SimpleGraph (V m)} {z : V m} {Λ : Layout G z k r s b K t}
    {W : FixedPart Λ n}

abbrev auxCenters (W : FixedPart Λ n) := Λ.sites.stars \ W.Q
abbrev Aux (W : FixedPart Λ n) := ↥(auxCenters W)
structure Pieces (W : FixedPart Λ n) where
  forest : Parts G Λ.forest.A t
  col : V m → Bool
  alt : ∀ v u, G.Adj v u → col v ≠ col u
  tips : Aux W → Finset (V m)
  eight : ∀ i, (tips i).card = 8
  adj : ∀ i v, v ∈ tips i → G.Adj i.val v
  phase : Bool
  free : EndsFree W phase

theorem pieces_exist (W : FixedPart Λ n) (ht : G.IsTree) (hm : 128*n+100 ≤ m+1) :
    Nonempty (Pieces W) := by
  obtain ⟨U⟩ := partition_exists Λ.forest.small
  obtain ⟨col,hcol⟩ := bipartition ht z
  have h (i : Aux W) : ∃ T ⊆ G.neighborFinset i.val, T.card = 8 :=
    exists_subset_card_eq (by rw [SimpleGraph.card_neighborFinset_eq_degree]
                              exact Λ.sites.high _ (mem_sdiff.mp i.property).1)
  choose T hh hc using h
  obtain ⟨P,hP⟩ := prefix_holes W hm
  exact ⟨⟨U,col,hcol,T,hc,fun i v hv => (G.mem_neighborFinset _ _).mp (hh _ hv),P,hP⟩⟩

theorem aux_card (W : FixedPart Λ n) : Fintype.card (Aux W) = s-28*n := by
  rw [Fintype.card_coe,auxCenters]
  have := card_sdiff_add_card_eq_card W.sub
  rw [Λ.sites.scount,W.count] at this;omega

theorem aux_site (i : Aux W) : i.val ∈ Λ.sites.stars := (mem_sdiff.mp i.property).1

namespace Pieces
variable (U : Pieces W)
abbrev Ordinary := ↥U.forest.ids
def star (i : Aux W) := insert i.val (U.tips i)
theorem not_tip (i : Aux W) : i.val ∉ U.tips i := fun hv => (U.adj i _ hv).ne rfl

theorem star_size (i : Aux W) : (U.star i).card = 9 := by
  rw [star,card_insert_of_not_mem (U.not_tip i),U.eight]

theorem near (i : Aux W) {x} (hx : x ∈ U.star i) : Near G 1 i.val x := by
  rcases mem_insert.mp hx with rfl|hx
  · exact Near.refl _
  exact (Near.refl _).append (U.adj i x hx)

theorem no_parent (i : Aux W) {x} (hx : x ∈ U.star i) : x ∉ Λ.sites.parents := by
  intro hp
  have he := Λ.sites.separated.apart _ (mem_union_right _ (aux_site i)) _
    (mem_union_left _ hp) ((U.near i hx).mono (by decide))
  exact disjoint_left.mp Λ.sites.apart hp (he ▸ aux_site i)

theorem inner (i : Aux W) {x y} (hx : x ∈ U.star i) (hy : y ∈ U.star i) (h : G.Adj x y) :
    (x = i.val ∧ y ∈ U.tips i) ∨ (y = i.val ∧ x ∈ U.tips i) := by
  rcases mem_insert.mp hx with hx|hx <;> rcases mem_insert.mp hy with hy|hy
  · exact (h.ne (hx.trans hy.symm)).elim
  · exact Or.inl ⟨hx,hy⟩
  · exact Or.inr ⟨hy,hx⟩
  have h₁ := U.alt _ _ (U.adj i x hx)
  have h₂ := U.alt _ _ (U.adj i y hy)
  have h₃ := U.alt _ _ h
  cases he : U.col i.val <;> simp [he] at h₁ h₂ <;> simp [h₁,h₂] at h₃

theorem star_edges (i : Aux W) : (internal G (U.star i)).card = 8 := by
  have he : internal G (U.star i) = (U.tips i).image fun x => s(i.val,x) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ v w =>
      constructor
      · intro hu
        obtain ⟨hv,hw,ha⟩ := edge_ends (G:=G) (S:=U.star i) (inr_mem_disjSum.mpr hu)
        rcases U.inner _ hv hw ha with ⟨rfl',hy⟩|⟨rfl',hy⟩
        · exact mem_image.mpr ⟨w,hy,by rw [rfl']⟩
        exact mem_image.mpr ⟨v,hy,by rw [rfl',Sym2.eq_swap]⟩
      intro he
      obtain ⟨x,hx,he⟩ := mem_image.mp he
      rw [← he]
      exact mem_inter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr (U.adj _ _ hx)),
        mk_mem_sym2_iff.mpr ⟨mem_insert_self _ _,mem_insert_of_mem hx⟩⟩
  rw [he,card_image_of_injOn,U.eight]
  intro u _ v _ he
  rcases Sym2.eq_iff.mp he with he|he
  · exact he.2
  exact he.2.trans he.1

theorem sep_aux (i l : Aux W) (hne : i.val ≠ l.val) (v) (hv : v ∈ U.star i) (w)
    (hw : w ∈ U.star l) : v ≠ w ∧ ¬ G.Adj v w := by
  have hh (h : Near G 1 v w) := hne (Λ.sites.separated.apart _ (mem_union_right _ (aux_site i))
    _ (mem_union_right _ (aux_site l))
    ((((U.near _ hv).trans h).trans (U.near _ hw).symm).mono (by decide)))
  exact ⟨fun he => hh (he ▸ Near.refl _),fun he => hh ((Near.refl _).append he)⟩

theorem sep_cross (i : U.Ordinary) (l : Aux W) (v) (hv : v ∈ U.forest.block i)
    (w) (hw : w ∈ U.star l) : v ≠ w ∧ ¬ G.Adj v w := by
  have hh (h : Near G 1 w v) := Λ.star_far v (U.forest.sub _ i.property hv) _ (aux_site l)
    (((U.near _ hw).trans h).mono (by decide))
  exact ⟨fun he => hh (he ▸ Near.refl _),fun he => hh ((Near.refl _).append he.symm)⟩

end Pieces

end RandomTree.Supply.Box
