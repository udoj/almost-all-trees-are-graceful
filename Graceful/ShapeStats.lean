import Graceful.ShapeBranch

noncomputable section
namespace RandomTree.Shapes.Species
open Finset Filter
open scoped Classical Topology
variable {T : Type} (S : Species T)

def fold (step : T → ℕ → ℕ) (x : T) : ℕ :=
  step x (((S.kids x).pmap (fun y _ => fold step y)
    (fun y hy => S.smaller hy) (p:=fun y => S.size y < S.size x)).sum)
termination_by S.size x
decreasing_by assumption

theorem fold_eq (step : T → ℕ → ℕ) (x : T) :
    S.fold step x = step x (((S.kids x).map (S.fold step)).sum) := by
  rw [fold,Multiset.pmap_eq_map]

def hits (H : T) := S.fold (fun x n => n + if x = H then 1 else 0)

def span (L : ℕ) := S.fold fun x n =>
  if (S.kids x).card = 1 ∧ S.size x ≤ L+1 then 1 else n+1

def bare := S.fold fun x n => if (S.kids x).card = 1 then 1 else n+1

def delay (L : ℕ) : ℕ → T → ℕ
  | 0 => S.span L
  | i+1 => fun x => ((S.kids x).map (delay L i)).sum + 1

theorem hits_eq (H x : T) :
    S.hits H x = ((S.kids x).map (S.hits H)).sum + if x = H then 1 else 0 :=
  S.fold_eq _ x

theorem span_eq (L : ℕ) (x : T) :
    S.span L x = if (S.kids x).card = 1 ∧ S.size x ≤ L+1 then 1
      else ((S.kids x).map (S.span L)).sum + 1 := S.fold_eq _ x

theorem bare_eq (x : T) :
    S.bare x = if (S.kids x).card = 1 then 1
      else ((S.kids x).map S.bare).sum + 1 := S.fold_eq _ x

end RandomTree.Shapes.Species
