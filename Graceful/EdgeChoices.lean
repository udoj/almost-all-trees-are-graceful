import Graceful.NumericalSlots

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

def distances (m : ℕ) := Ico (m/8) (m/4)
def move (x : Label m) (d : ℕ) :=
  lab m (if 2*x.val ≤ m then x.val+d else x.val-d)
def arm (b : Bool) (x : Label m) (d : ℕ) : Slots m := {site b (move x d),diff d}
def arms (U : Slots m) (b : Bool) (x : Label m) := kept (distances m) (arm b x) U

theorem moved {d : ℕ} (hd : d ∈ distances m) (x : Label m) :
    distLabel x (move x d) = d := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hd
  unfold distLabel move lab
  dsimp
  split <;> omega

def middle (k : ℕ) := Ico (k/3) (2*k/3)
def ends (m d i : ℕ) : Slots m := {pos (lab m i),pos (lab m (i+d))}
def pairs (U : Slots m) (d : ℕ) := kept (middle (m-d)) (ends m d) U

def ManyArms (U : Slots m) (q : ℝ) := ∀ b x, q^2*m/50 ≤ (arms U b x).card
def ManyPairs (U : Slots m) (K : ℕ) (q : ℝ) :=
  ∀ d, 1 ≤ d → d ≤ m-K → q^2*((m-d:ℕ):ℝ)/50 ≤ (pairs U d).card

variable (a : Size m K q ξ p)
include a

theorem Size.arm (b : Bool) (x : Label m) : Risk (m:=m) p K q ξ 1
    (fun U => q^2*m/50 ≤ (arms U b x).card) := by
  have hm := a.N
  have hh := a.upper
  have h : Requests K m 2 (distances m) (Supply.arm b x) := by
    refine ⟨by omega,by decide,?_,?_,?_⟩
    · have h1 := (thin_empty (m:=m) (distances m)).diff (f:=id)
        (by intro i hi; obtain ⟨_,hh'⟩ := mem_Ico.mp hi; change i ≤ m;omega) injective_id.injOn
      refine h1.site b (f:=move x) ?_
      intro i hi j hj he
      rw [← moved hi x,← moved hj x,he]
    · intro i hi u hu
      obtain ⟨hd,he⟩ := mem_Ico.mp hi
      simp only [Supply.arm,mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact valid_site _ _ (.inl (by omega))
      exact valid_diff (by omega) (by omega) hh
    intro i _
    cases b <;> simp [Reserve.Coherent,Supply.arm,site,draw,tint]
  exact h.plenty a (by rw [distances,Nat.card_Ico];omega)

theorem Size.pairs (d : ℕ) (hd : 1 ≤ d) (hu : d ≤ m-K) :
    Risk (m:=m) p K q ξ 1 (fun U => q^2*((m-d:ℕ):ℝ)/50 ≤ (Supply.pairs U d).card) := by
  have hh := a.upper
  have hk := a.length
  have hd' (i : ℕ) (hi : i ∈ middle (m-d)) : i+d ≤ m := by
    obtain ⟨_,hi'⟩ := mem_Ico.mp hi
    omega
  have h : Requests K (m-d) 2 (middle (m-d)) (ends m d) := by
    refine ⟨by omega,by decide,?_,?_,?_⟩
    · have h1 := (thin_empty (m:=m) (middle (m-d))).num true (f:=fun i => i+d)
        hd' (fun _ _ _ _ h => Nat.add_right_cancel h)
      exact h1.num true (f:=id) (fun i hi => (Nat.le_add_right _ _).trans (hd' i hi)) injective_id.injOn
    · intro i hi u hu'
      have h0 := hd' i hi
      simp only [ends,mem_insert,mem_singleton] at hu'
      rcases hu' with rfl|rfl
      · exact valid_site true _ (.inl (by simp [lab];omega))
      exact valid_site true _ (.inr (by simp [lab];omega))
    intro i _
    simp [Reserve.Coherent,ends,tint]
  exact h.plenty a (by rw [middle,Nat.card_Ico];omega)

theorem Size.choices : Risk (m:=m) p K q ξ (2*(m+1)*1+(m+1)*1)
    (fun U => ManyArms U q ∧ ManyPairs U K q) := by
  have har := Risk.all (m:=m) (I:=Bool × Label m)
    (F:=fun z U => q^2*m/50 ≤ (arms U z.1 z.2).card) (fun z => a.arm z.1 z.2)
  have hpr := Risk.all (m:=m) (I:=Label m)
    (F:=fun d U => 1 ≤ d.val → d.val ≤ m-K →
      q^2*((m-d.val:ℕ):ℝ)/50 ≤ (Supply.pairs U d.val).card) (n:=1) (p:=p) (K:=K) (q:=q) (ξ:=ξ)
    (by
      intro d
      by_cases h : 1 ≤ d.val ∧ d.val ≤ m-K
      · exact (a.pairs _ h.1 h.2).weaken (fun _ he _ _ => he)
      exact Risk.trivial (fun _ h1 h2 => (h ⟨h1,h2⟩).elim))
  simp only [Label,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at har hpr
  refine (har.both hpr).weaken ?_
  exact fun _ ⟨ha,hp⟩ => ⟨fun b x => ha (b,x),fun d hd hu => hp ⟨d,by omega⟩ hd hu⟩

end RandomTree.Supply
