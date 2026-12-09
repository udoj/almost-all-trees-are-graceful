import Graceful.PieceLaws

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}

abbrev Test (m : ℕ) := V m → Finset (V m) → (V m → Law (V m)) → ℝ

def askToken (x : V m) : Test m := fun v _ _ => mark (v=x)
def askSize (f : Finset (V m) → ℕ) : Test m := fun _ A _ => (f A:ℝ)
def askPos (A : Finset (V m)) (x : V m) (c : Hue) : Test m :=
  fun _ S P => ∑ v ∈ S.filter (fun v => ink A v = c), (P v).mass x
def askDiff (G : SimpleGraph (V m)) (d : ℕ) : Test m :=
  fun _ S P => mean (product P) fun f => countAt (internal G S) (partialLength f) d

structure Levels (m D h j M : ℕ) where
  num : 0 < M
  T : Fin M → ℕ
  geom : ∀ i, Geometry m D h j (T i)
  sep : ∀ i l, i < l → 2*T i ≤ T l

def freq (M : ℕ) (f : Fin M → ℝ) := (∑ i, f i)/(M:ℝ)

theorem freq_le {M : ℕ} (h : 0 < M) {f : Fin M → ℝ} {x : ℝ}
    (hx : ∀ i, f i ≤ x) : freq M f ≤ x := by
  rw [freq,div_le_iff₀ (by positivity)]
  simpa [mul_comm] using sum_le_sum (s:=univ) fun i _ => hx i

theorem le_freq {M : ℕ} (h : 0 < M) {f : Fin M → ℝ} {x : ℝ}
    (hx : ∀ i, x ≤ f i) : x ≤ freq M f := by
  rw [freq,le_div_iff₀ (by positivity)]
  simpa [mul_comm] using sum_le_sum (s:=univ) fun i _ => hx i

variable {G : SimpleGraph (V m)} {z : V m} {Λ : Layout G z k r s b K t}
    {W : FixedPart Λ n}
variable {D T M : ℕ} {ε : ℝ}
namespace Pieces
variable (U : Pieces W)

def cWeight (p : Law Hue) : U.Cell D j T → ℝ
  | .inl _ => 1/((plain m D T).card:ℝ)
  | .inr e => D/4/(Fintype.card (Aux W):ℝ)*factorAt p j (4*(D*e.2.2.val))

theorem cpos (p : Law Hue) (u : U.Cell D j T) : 0 ≤ U.cWeight p u := by
  cases u <;> simp only [cWeight]
  · positivity
  exact mul_nonneg (by positivity) (factor_range _ _ _).1

def level (p : Law Hue) (g : Geometry m D (4+28*n) j T) (F : Test m) :=
  ∑ e : U.Cell D j T, U.cWeight p e * F (U.token (U.owner e))
    (U.vertices (U.owner e)) (U.P g.width e)

def leftSum (g : Geometry m D (4+28*n) j T) (F : Test m) :=
  ∑ v : U.Ordinary, ∑ i : ↥(plain m D T), (1/((plain m D T).card:ℝ)) *
    F v.val (U.forest.block v) (fun x => forestLaw m D i.val g.width.pos (U.col x))

def rightSum (p : Law Hue) (g : Geometry m D (4+28*n) j T) (F : Test m) :=
  ∑ v : Aux W, ∑ e : StarIx D (4+28*n) j T,
    (D/4/(Fintype.card (Aux W):ℝ)*factorAt p j (4*(D*e.2.val))) *
      F v.val (U.star v) (U.sun D e.2.val g.width e.1 v)

theorem decomp (p : Law Hue) (g : Geometry m D (4+28*n) j T) (F : Test m) :
    U.level p g F = U.leftSum g F + U.rightSum p g F := by
  rw [level,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  rfl

variable (p : Law Hue) (J : Levels m D (4+28*n) j M)
abbrev Batch (J : Levels m D (4+28*n) j M) := Σ i : Fin M, U.Cell D j (J.T i)

def blend (ht : G.IsTree) (hd : Width D) (ε : ℝ) (he : ε ≤ 1) :
    Family W (U.Batch J) (3/(D:ℝ)) (2*(t+9)) where
  part e := U.vertices (U.owner e.2)
  token e := U.token (U.owner e.2)
  P e := U.P hd e.2
  weight e := ((1-ε)/(M:ℝ))*U.cWeight p e.2
  pos e := mul_nonneg (div_nonneg (sub_nonneg.mpr he) (by positivity)) (U.cpos _ _)
  spread e := U.atoms (J.geom e.1) e.2
  size e := by
    rw [slotsOf,card_disjSum]
    have h := U.card (U.owner e.2)
    have h' := forest_edges ht (U.vertices (U.owner e.2))
    omega
  sub e := U.avail _
  inside e := U.core _
  apart e l := U.apart _ _
  avoid e := U.avoid (J.geom e.1) e.2
  short e := U.legal (J.geom e.1) e.2

def mixture (ε : ℝ) (F : Test m) := (1-ε)*freq M (fun i => U.level p (J.geom i) F)

theorem mixture_eq (ht : G.IsTree) (hd : Width D) (he : ε ≤ 1) (F : Test m) :
    let B := U.blend p J ht hd ε he
    ∑ e, B.weight e * F (B.token e) (B.part e) (B.P e) = U.mixture p J ε F := by
  dsimp only
  rw [Fintype.sum_sigma,mixture,freq]
  change (∑ i : Fin M, ∑ e : U.Cell D j (J.T i), ((1-ε)/(M:ℝ)*U.cWeight p e) *
    F (U.token (U.owner e)) (U.vertices (U.owner e)) (U.P hd e)) = _
  simp only [level,mul_assoc,← mul_sum]
  ring

end Pieces

end RandomTree.Supply.Box
