import Graceful.DifferenceCount

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

variable {d : ℕ} {i l : ↥U} {e : PathIn U}

def radius (m : ℕ) : Slot (m+1) → ℕ
  | pos u => max 1 (min u.val (m-u.val))
  | _ => m

theorem rare (hi : i ∈ (regular U)ᶜ) : ∃ d, i.val = diff d ∧ 9*m < 10*d := by
  have hh := mem_compl.mp hi
  cases h : i.val <;> simp [regular,h,largeDiff] at hh ⊢
  exact hh

theorem rare_data (h : e ∈ marginal (family U i) l) (hi : i.val = diff d) (hne : i ≠ l) :
    e.val.2.1.val ∈ middle (m-d) ∧ e.val.2.2.val = e.val.2.1.val+d ∧
    e.val.1 = move e.val.2.1 (distLabel e.val.1 e.val.2.1) ∧
    (l.val = parent e.val.1 ∨ l.val = pos e.val.2.1 ∨ l.val = pos e.val.2.2 ∨
      l.val = diff (distLabel e.val.1 e.val.2.1)) := by
  obtain ⟨he,hl⟩ := mem_filter.mp h
  have hx := fam_spec he
  rw [hi,specified] at hx
  refine ⟨hx.1,hx.2.1,hx.2.2.1,?_⟩
  have hh : l.val ≠ diff (distLabel e.val.2.1 e.val.2.2) := by
    intro h'
    have hy := hx.2.1
    apply hne
    apply Subtype.ext
    rw [hi,h'];congr 1;unfold distLabel;omega
  exact (mem_block.mp hl).imp_right (fun h => h.imp_right
    (fun hj => hj.imp_right (fun ht => ht.resolve_right hh)))

theorem label_projection (hi : i.val = diff d) (hne : i ≠ l) (hd : 9*m < 10*d)
    {x : Label m} (hl : l.val = pos x) (hk : 10000 ≤ m-d)
    (h : e ∈ marginal (family U i) l) :
    e.val.2.2.val = e.val.2.1.val+d ∧
    (x.val = e.val.2.1.val ∨ x.val = e.val.2.2.val) ∧
    radius m l.val ≤ m-d ∧ m-d ≤ 4*radius m l.val := by
  obtain ⟨ha,hb,_,hu⟩ := rare_data h hi hne
  obtain ⟨h1,h2⟩ := mem_Ico.mp ha
  simp only [hl,Slot.pos.injEq,reduceCtorEq,false_or,or_false] at hu
  have hh : x.val = e.val.2.1.val ∨ x.val = e.val.2.2.val :=
    hu.imp (congrArg Fin.val) (congrArg Fin.val)
  refine ⟨hb,hh,?_⟩
  rw [hl,radius]
  omega

theorem projection_at_pos (hi : i.val = diff d) (hne : i ≠ l) (hd : 9*m < 10*d)
    {x : Label m} (hl : l.val = pos x) (hk : 10000 ≤ m-d) :
    (marginal (family U i) l).card ≤ m+1 := by
  refine le_trans ?_ (show (univ : Finset (Label m)).card ≤ m+1 by simp [Label])
  apply card_le_card_of_injOn (fun e : PathIn U => e.val.1) (fun _ _ => mem_univ _)
  intro a ha b hb he
  obtain ⟨ha1,ha2,_,_⟩ := label_projection hi hne hd hl hk ha
  obtain ⟨hb1,hb2,_,_⟩ := label_projection hi hne hd hl hk hb
  exact Subtype.ext (Prod.ext he (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

theorem projection_away (hi : i.val = diff d) (hne : i ≠ l) (hl : ∀ x, l.val ≠ pos x) :
    (marginal (family U i) l).card ≤ m-d := by
  rw [← card_range (m-d)]
  apply card_le_card_of_injOn (fun e : PathIn U => e.val.2.1.val)
  · intro e he
    have h := (mem_Ico.mp (rare_data he hi hne).1).2
    apply mem_range.mpr
    dsimp only
    omega
  intro a ha b hb he
  dsimp only at he
  obtain ⟨_,ha1,ha2,ha3⟩ := rare_data ha hi hne
  obtain ⟨_,hb1,hb2,hb3⟩ := rare_data hb hi hne
  have hx := Fin.ext he
  have hy : a.val.2.2 = b.val.2.2 := Fin.ext (by omega)
  refine Subtype.ext (Prod.ext ?_ (Prod.ext hx hy))
  simp only [hl, false_or] at ha3 hb3
  rcases ha3 with hp|hd
  · rw [hp] at hb3
    simpa using hb3
  rw [hd] at hb3
  have hd' : distLabel a.val.1 a.val.2.1 = distLabel b.val.1 b.val.2.1 := by simpa using hb3
  exact ha2.trans ((congrArg₂ move hx hd').trans hb2.symm)

end RandomTree.Supply
