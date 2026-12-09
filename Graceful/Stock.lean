import Graceful.PositionLinks
import Graceful.LengthLinks

/-! A single draw works for all endpoints, including endpoints chosen
after the draw. The excluded slots may also be chosen afterwards. -/
noncomputable section
namespace RandomTree.Reserve
open Finset Function Placement Slot Colour Real Filter
open scoped Classical Topology
variable {N m : ℕ} {hn : 0 < N} {U : Slot N → Prop}

def Supply (U : Slot N → Prop) (m : ℕ) (P : Task N) :=
  ∀ B : Finset (Slot N), B.card ≤ m →
    ∃ Z, P Z ∧ ∀ i ∈ Z, U i ∧ i ∉ B

structure Stock (U : Slot N → Prop) (m : ℕ) : Prop where
  hubs : ∀ b, Supply U m (hub b)
  near : ∀ b (a c : Fin N), a.val < c.val → Central a ∨ Central c → Supply U m (link b a c)
  middle : ∀ d e, Ordinary N d → Ordinary N e → Supply U m (bridge N d e)
  across : ∀ d s, Ordinary N d → Pivot N s → Supply U m (shift N d s)
  aux : Supply U m (auxiliary N)
  path : Supply U m privatePath

def gated (p : Prop) (P : Task N) : Task N := if p then P else fun _ => True

def program (a c : Fin N) : Fin 8 → Task N
  | 0 => hub false
  | 1 => hub true
  | 2 => gated (a.val < c.val ∧ (Central a ∨ Central c)) (link false a c)
  | 3 => gated (a.val < c.val ∧ (Central a ∨ Central c)) (link true a c)
  | 4 => gated (Ordinary N a.val ∧ Ordinary N c.val) (bridge N a.val c.val)
  | 5 => gated (Ordinary N a.val ∧ Pivot N c.val) (shift N a.val c.val)
  | 6 => auxiliary N
  | 7 => privatePath

def jobs (j : Fin 8 × Fin N × Fin N) := program j.2.1 j.2.2 j.1

theorem job_samples (hN : 1000 ≤ N) (j : Fin 8 × Fin N × Fin N) : Samples hn (jobs j) := by
  obtain ⟨b,a,c⟩ := j
  simp only [jobs]
  fin_cases b
  · exact hub_samples hN false
  · exact hub_samples hN true
  · change Samples hn (gated _ (link false a c))
    unfold gated
    split
    next h => exact link_samples hN false h.1 h.2
    exact Samples.trivial _
  · change Samples hn (gated _ (link true a c))
    unfold gated
    split
    next h => exact link_samples hN true h.1 h.2
    exact Samples.trivial _
  · change Samples hn (gated _ (bridge N a.val c.val))
    unfold gated
    split
    next h => exact bridge_samples hN h.1 h.2
    exact Samples.trivial _
  · change Samples hn (gated _ (shift N a.val c.val))
    unfold gated
    split
    next h => exact shift_samples hN h.1 h.2
    exact Samples.trivial _
  · exact aux_samples hN
  exact private_samples hN

theorem stock_of_jobs (hn : 0 < N) (h : ∀ j, Supply U m (jobs j)) : Stock U m := by
  let o : Fin N := ⟨0,hn⟩
  refine ⟨?_,?_,?_,?_,h (6,o,o),h (7,o,o)⟩
  · intro b;cases b
    · exact h (0,o,o)
    exact h (1,o,o)
  · intro b a c h₁ h₂
    cases b
    · have hh := h (2,a,c)
      simpa [jobs,program,gated,h₁,h₂] using hh
    have hh := h (3,a,c)
    simpa [jobs,program,gated,h₁,h₂] using hh
  · intro d e hd he
    have h₁ : d < N := by unfold Ordinary at hd;omega
    have h₂ : e < N := by unfold Ordinary at he;omega
    simpa [jobs,program,gated,hd,he] using h (4,⟨d,h₁⟩,⟨e,h₂⟩)
  intro d s hd hs
  have h₁ : d < N := by unfold Ordinary at hd;omega
  have h₂ : s < N := by unfold Pivot at hs;omega
  simpa [jobs,program,gated,hd,hs] using h (5,⟨d,h₁⟩,⟨s,h₂⟩)

def stocked (q : ℝ) (y : Draw N → Hue) := ∀ hn, Stock (available hn y) (allowance q N)

theorem stock_bound {p : Law Hue} {q : ℝ} (hq : 0 < q) (hp : ∀ i, q ≤ p.mass i)
    (hN : 1000 ≤ N) :
    prob (product fun _ : Draw N => p) (fun y => ¬ stocked q y) ≤
      8*(N:ℝ)*N*2*exp (-(exponent q*N)) := by
  have hh := all_samples (hn:=show 0 < N by omega) (by omega) hq hp jobs (job_samples hN)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc] at hh
  refine le_trans ?_ hh
  unfold prob
  apply mono
  intro x
  split
  next h =>
    have hn : 0 < N := by omega
    have hf : ¬ ∀ j, Enough hn (jobs j) (allowance q N) x :=
      fun hc => h (fun _ => stock_of_jobs hn hc)
    rw [if_pos hf]
  split <;> norm_num

end RandomTree.Reserve
