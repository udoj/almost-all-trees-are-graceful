import Graceful.AggregateBounds

noncomputable section
namespace RandomTree.Supply.Box
open Finset Function Prune Colour Screen Placement
open scoped Classical Topology
variable {m n k r s b K t j d : ℕ} {q ξ δ : ℝ} {p : Law Hue}

abbrev V (m : ℕ) := Fin (m+1)
abbrev Map (m : ℕ) := V m → V m
abbrev Role (m : ℕ) := V m ⊕ Sym2 (V m)

def slotsOf (G : SimpleGraph (V m)) (S : Finset (V m)) : Finset (Role m) :=
  S.disjSum (internal G S)

def num (f : Map m) : Role m → ℕ := Sum.elim (fun v => (f v).val) (partialLength f)
def key (f : Map m) : Role m → Index m :=
  Sum.elim (fun v => (false,f v)) (fun e => (true,lab m (partialLength f e)))

def deps : Role m → Finset (V m) := Sum.elim (fun v => {v}) (fun e => univ.filter (fun i => i ∈ e))

variable {G : SimpleGraph (V m)} {S : Finset (V m)} {u v : Role m}

theorem short (f : Map m) (e : Sym2 (V m)) : partialLength f e ≤ m := by
  induction e using Sym2.inductionOn with
  | _ a b => change ((↑(f a).val:ℤ)-(f b).val).natAbs ≤ m; omega

theorem key_num (f : Map m) (u : Role m) : (key f u).2.val = num f u := by
  cases u with
  | inl v => rfl
  | inr e => exact min_eq_left (short f e)

theorem edge_ends {a b : V m} (h : Sum.inr s(a,b) ∈ slotsOf G S) :
    a ∈ S ∧ b ∈ S ∧ G.Adj a b := by
  have h' : s(a,b) ∈ internal G S := inr_mem_disjSum.mp h
  obtain ⟨ha,hb⟩ := mem_inter.mp h'
  exact ⟨(mk_mem_sym2_iff.mp hb).1,(mk_mem_sym2_iff.mp hb).2,
    G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp ha)⟩

theorem deps_nonempty (u : Role m) : (deps u).Nonempty := by
  rcases u with a|e
  · exact singleton_nonempty a
  induction e using Sym2.inductionOn with
  | _ a b => exact ⟨a,by simp [deps,Sym2.mem_iff]⟩

theorem deps_inj (hu : u ∈ slotsOf G S) (hv : v ∈ slotsOf G S)
    (he : deps u = deps v) : u = v := by
  rcases u with a|e <;> rcases v with b|f
  · simpa [deps,Sym2.mem_iff] using he
  · induction f using Sym2.inductionOn with
    | _ c d =>
      have ha := (edge_ends hv).2.2.ne
      have hh : ∀ i, i = a ↔ i = c ∨ i = d := fun i => by
        simpa [deps,Sym2.mem_iff] using (Finset.ext_iff.mp he i)
      exact (ha (((hh c).mpr (.inl rfl)).trans ((hh d).mpr (.inr rfl)).symm)).elim
  · induction e using Sym2.inductionOn with
    | _ c d =>
      have ha := (edge_ends hu).2.2.ne
      have hh : ∀ i, i = b ↔ i = c ∨ i = d := fun i => by
        simpa [deps,Sym2.mem_iff] using (Finset.ext_iff.mp he.symm i)
      exact (ha (((hh c).mpr (.inl rfl)).trans ((hh d).mpr (.inr rfl)).symm)).elim
  · exact congrArg Sum.inr (Sym2.ext (fun i => by simpa [deps,Sym2.mem_iff] using Finset.ext_iff.mp he i))

theorem unchanged (f : Map m) {i : V m} (hi : i ∉ deps u) (x : V m) :
    num (update f i x) u = num f u := by
  rcases u with a|e
  · simp [deps,Sym2.mem_iff] at hi
    simp [num,Ne.symm hi]
  induction e using Sym2.inductionOn with
  | _ a b =>
    simp [deps,Sym2.mem_iff] at hi
    change distLabel _ _ = distLabel (f a) (f b)
    simp [Ne.symm hi.1,Ne.symm hi.2]

def mark (P : Prop) : ℝ := if P then 1 else 0

theorem mark_nn (P : Prop) : 0 ≤ mark P := by unfold mark;split <;> norm_num
theorem mark_le (P : Prop) : mark P ≤ 1 := by unfold mark;split <;> norm_num
theorem mark_mono {P Q : Prop} (h : P → Q) : mark P ≤ mark Q := by
  unfold mark;split_ifs <;> norm_num; tauto

theorem mark_exists {I : Type} (s : Finset I) (P : I → Prop) :
    mark (∃ i ∈ s, P i) ≤ ∑ i ∈ s, mark (P i) := by
  by_cases h : ∃ i ∈ s, P i
  · rw [show mark _ = 1 from if_pos h]
    obtain ⟨i,hi,hp⟩ := h
    exact (show (1:ℝ) = mark (P i) from (if_pos hp).symm).trans_le
      (single_le_sum (f:=fun x => mark (P x)) (fun _ _ => mark_nn _) hi)
  rw [show mark _ = 0 from if_neg h]
  exact sum_nonneg fun _ _ => mark_nn _

end RandomTree.Supply.Box
