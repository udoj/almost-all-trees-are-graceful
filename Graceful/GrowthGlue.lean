import Graceful.ShapeSpecies

/-! Finite estimates for growth of rooted classes. Grafting a single
child need not be injective. It is injective when that child is larger
than the tree to which it is attached. -/
noncomputable section
namespace RandomTree.Shapes.Species
open Finset Filter
open scoped Classical Topology

variable {T : Type} (S : Species T)

def graft (x y : T) := S.root (y ::ₘ S.kids x)

theorem graft_size (x y : T) : S.size (S.graft x y) = S.size x + S.size y := by
  rw [graft,S.root_size,Multiset.map_cons,Multiset.sum_cons,S.size_eq x]
  omega

theorem graft_inj {x y u v : T} (h : S.graft x y = S.graft u v)
    (hy : S.size u ≤ S.size y) : x = u ∧ y = v := by
  have e := congrArg S.kids h
  simp only [graft,S.kids_root] at e
  rcases Multiset.cons_eq_cons.mp e with ⟨e₁,e₂⟩|⟨_,m,_,hm⟩
  · exact ⟨S.kids.injective e₂,e₁⟩
  have h' : y ∈ S.kids u := by rw [hm];simp
  exact (not_lt_of_ge hy (S.smaller h')).elim

theorem graft_lower (A : Finset T) {n : ℕ} (hn : 2*A.sup S.size < n) :
    (∑ x ∈ A, (S.level (n-S.size x)).card) ≤ (S.level n).card := by
  have hA (x : T) (hx : x ∈ A) : S.size x ≤ A.sup S.size := le_sup hx
  let B : T → Finset T := fun x => S.level (n-S.size x)
  have h : (A.sigma B).card ≤ (S.level n).card := by
    refine card_le_card_of_injOn (fun p => S.graft p.1 p.2) ?_ ?_
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy⟩ := mem_sigma.mp h
      have hh : S.size y = n - S.size x := S.mem_level.mp hy
      have h₁ : S.size x ≤ A.sup S.size := hA x hx
      exact S.mem_level.mpr ((S.graft_size x y).trans (by omega))
    rintro ⟨x,y⟩ h ⟨u,v⟩ h' e
    obtain ⟨hx,hy⟩ := mem_sigma.mp h
    have hh : S.size y = n - S.size x := S.mem_level.mp hy
    have h₁ : S.size x ≤ A.sup S.size := hA x hx
    have h₂ : S.size u ≤ A.sup S.size := hA u (mem_sigma.mp h').1
    have hu : S.graft x y = S.graft u v := e
    obtain ⟨rfl,rfl⟩ := S.graft_inj hu (by omega)
    rfl
  rw [card_sigma] at h
  exact h

theorem inhabited_level (n : ℕ) (hn : 0 < n) : 1 ≤ (S.level n).card := by
  suffices ∃ x, S.size x = n by
    obtain ⟨x,hx⟩ := this
    exact card_pos.mpr ⟨x,S.mem_level.mpr hx⟩
  induction n,hn using Nat.le_induction with
  | base => exact ⟨S.root 0,by simp [S.root_size]⟩
  | succ n _ ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨S.root {x},by simp [S.root_size,hx]⟩

theorem cover_step (n : ℕ) :
    S.box (n+1) ⊆ insert (S.root 0)
      ((S.box n ×ˢ S.box n).image fun p => S.graft p.1 p.2) := by
  intro x hx
  by_cases h : S.kids x = 0
  · exact mem_insert.mpr (.inl (by rw [← h,S.root_kids]))
  obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨m,hm⟩ := Multiset.exists_cons_of_mem hy
  have he : S.graft (S.root m) y = x := by rw [graft,S.kids_root,← hm,S.root_kids]
  have hs := S.graft_size (S.root m) y
  rw [he] at hs
  have h₁ := S.pos y
  have h₂ := S.pos (S.root m)
  have h₃ := S.mem_box.mp hx
  exact mem_insert_of_mem (mem_image.mpr ⟨(S.root m,y),
    mem_product.mpr ⟨S.mem_box.mpr (by dsimp;omega),S.mem_box.mpr (by dsimp;omega)⟩,he⟩)

theorem box_quarter (n : ℕ) :
    (∑ x ∈ S.box n, (1/4:ℝ)^S.size x) ≤ 1/2 := by
  induction n with
  | zero =>
    have hb : S.box 0 = ∅ :=
      eq_empty_iff_forall_not_mem.mpr fun x hx => not_le_of_gt (S.pos x) (S.mem_box.mp hx)
    rw [hb,sum_empty]
    norm_num
  | succ n ih =>
    let f := fun p : T × T => S.graft p.1 p.2
    let B := S.box n ×ˢ S.box n
    have hn : S.root 0 ∉ B.image f := by
      intro h
      obtain ⟨p,_,hp⟩ := mem_image.mp h
      have he := congrArg S.kids hp
      simp [f,graft] at he
    apply (sum_le_sum_of_subset_of_nonneg (S.cover_step n) (by intros;positivity)).trans
    rw [sum_insert hn]
    apply (add_le_add le_rfl (sum_image_le_of_nonneg (by intros;positivity))).trans
    have he : (∑ p ∈ B, (1/4:ℝ)^S.size (f p)) =
        (∑ x ∈ S.box n, (1/4:ℝ)^S.size x)^2 := by
      rw [pow_two,Finset.sum_mul,sum_product]
      refine sum_congr rfl ?_
      intro x _
      rw [Finset.mul_sum]
      exact sum_congr rfl fun y _ => by rw [show f (x,y) = S.graft x y from rfl,S.graft_size,pow_add]
    rw [he,S.root_size]
    have hs : 0 ≤ ∑ x ∈ S.box n, (1/4:ℝ)^S.size x := by positivity
    simp only [Multiset.map_zero,Multiset.sum_zero,zero_add,pow_one]
    nlinarith

end RandomTree.Shapes.Species
