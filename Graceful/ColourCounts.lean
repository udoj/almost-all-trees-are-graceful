import Graceful.FromFirst

noncomputable section
namespace RandomTree.Supply
open Finset Function Screen Placement Slot Colour Filter
open scoped Classical Topology
variable {m K L r : ℕ} {q ξ : ℝ} {p : Law Hue} {U : Slots m}

open Real
variable {x : Index m → Hue} {j : ℕ} {δ : ℝ}

def window (m j l : ℕ) := top m l (Icc 1 (m-j))
def aboveRange (m j : ℕ) := (Icc 1 m).filter (fun d => m-j < d)
def sample (S : Finset (Index m)) (c : Hue) : Test (Index m) Hue (Index m) where
  slots i := {i}
  want _ _ := c
  weight i := if i ∈ S then 1 else 0

theorem sample_cost (S : Finset (Index m)) (c : Hue) (i : Index m) :
    exposure (sample S c) i ≤ 1 := by
  simp [exposure,sample]
  split <;> norm_num

theorem sample_error {α : Type} {S : Finset α} {f : α → Index m} (hf : Set.InjOn f ↑S)
    (c : Hue) :
    Colour.score (sample (S.image f) c) x - forecast (fun _ => p) (sample (S.image f) c) =
      (((S.filter fun a => x (f a) = c).card:ℝ) - S.card*p.mass c) := by
  have hu : Colour.score (sample (S.image f) c) x =
      ∑ i ∈ S.image f, if x i = c then (1:ℝ) else 0 := by
    simp only [Colour.score,sample,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
    simp [Colour.hit]
  have hv : forecast (fun _ => p) (sample (S.image f) c) = (S.image f).card*p.mass c := by
    simp only [forecast,sample,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
    simp
  rw [hu,hv,card_image_of_injOn hf,sum_image hf,sum_boole]

def surveys (m j : ℕ) : (Bool ⊕ Label m) → Test (Index m) Hue (Index m)
  | .inl b => sample (univ.image fun i => (false,i)) (if b then 1 else 0)
  | .inr l => sample ((window m j l.val).image fun d => (true,lab m d)) 1

def Typical (p : Law Hue) (q : ℝ) (j : ℕ) (x : Index m → Hue) :=
  |((originalA x).card:ℝ)-((m+1:ℕ):ℝ)*p.mass 0| ≤ tol q*j/100 ∧
  |((originalP x).card:ℝ)-((m+1:ℕ):ℝ)*p.mass 1| ≤ tol q*j/100 ∧
  ∀ l, l ≤ m → |((window m j l ∩ originalD j x).card:ℝ) -
    (window m j l).card*p.mass 1| ≤ tol q*j/100

theorem typical_of_tests (h : Accurate (fun _ => p) (surveys m j) (fun _ => δ) x)
    (hd : δ ≤ tol q*j/100) : Typical p q j x := by
  have hf : Set.InjOn (fun i : Label m => (false,i)) ↑(univ : Finset (Label m)) :=
    fun _ _ _ _ e => congrArg Prod.snd e
  have h₀ := (h (.inl false)).le.trans hd
  have h₁ := (h (.inl true)).le.trans hd
  simp only [surveys,Bool.false_eq_true,if_false,if_true,sample_error hf,card_univ,
    Label,Fintype.card_fin] at h₀ h₁
  refine ⟨h₀,h₁,?_⟩
  intro l hl
  have hu (a) (ha : a ∈ window m j l) : a ≤ m :=
    (mem_Icc.mp (mem_filter.mp ha).1).2.trans (Nat.sub_le _ _)
  have hi : Set.InjOn (fun d => (true,lab m d)) ↑(window m j l) := by
    intro a ha b hb he
    have h' := congrArg (fun u : Index m => u.2.val) he
    simpa only [lab_val (hu a ha),lab_val (hu b hb)] using h'
  have he : window m j l ∩ originalD j x =
      (window m j l).filter fun d => x (true,lab m d) = 1 := by
    ext i
    simp only [originalD,window,top,mem_inter,mem_filter]
    tauto
  rw [he]
  have hh := (h (.inr ⟨l,by omega⟩)).le.trans hd
  simpa only [surveys,sample_error hi] using hh

end RandomTree.Supply
