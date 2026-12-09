import Graceful.Reflection

noncomputable section
namespace RandomTree.Placement
open Finset Function Slot Fractional
open scoped Classical
variable {N : ℕ} {U : Finset (Slot N)} {O : Finset ↥U}
abbrev PathIn (U : Finset (Slot N)) := ↥(paths U)
abbrev Record (U : Finset (Slot N)) :=
  Σ _ : ↥U, Σ _ : ↥U, PathIn U × PathIn U

def ordinary (O : Finset ↥U) (e : PathIn U) : Prop := block U e ⊆ O

def compares (O : Finset ↥U) (i t : ↥U) (p : PathIn U × PathIn U) : Prop :=
  reflectPair (side U i) p.1.val p.2.val ∧ focus (side U i) p.1.val = i.val ∧
    focus (side U i) p.2.val = t.val ∧ ordinary O p.1 ∧ ordinary O p.2

variable (W : Comparisons (incidence U) (side U) O)
def records : Finset (Record U) := (univ : Finset ↥U).sigma fun i => (univ : Finset ↥U).sigma (W.links i)

def valid : Prop :=
  ∀ i t, ∀ p ∈ W.links i t, compares O i t p

theorem valid_record (h : valid W) {z : Record U} (hz : z ∈ records W) :
    compares O z.1 z.2.1 z.2.2 := by
  have hh := mem_sigma.mp hz
  exact h z.1 z.2.1 z.2.2 (mem_sigma.mp hh.2).2

theorem record_unique (h : valid W) {z w : Record U} (hz : z ∈ records W) (hw : w ∈ records W)
    (hs : side U z.1 = side U w.1)
    (he : z.2.2.1 = w.2.2.1 ∨ z.2.2.2 = w.2.2.2) : z = w := by
  rcases z with ⟨i,t,e,f⟩
  rcases w with ⟨j,u,a,b⟩
  obtain ⟨he₁,hi,ht,_⟩ := valid_record W h hz
  obtain ⟨he₂,hj,hu,_⟩ := valid_record W h hw
  change side U i = side U j at hs
  change e = a ∨ f = b at he
  change reflectPair (side U i) e.val f.val at he₁
  change reflectPair (side U j) a.val b.val at he₂
  rw [hs] at he₁
  have hp : e = a ∧ f = b := by
    rcases he with hx|hx
    · subst a
      exact ⟨rfl,Subtype.ext (reflect_unique he₁ he₂)⟩
    subst b
    exact ⟨Subtype.ext (reflect_unique (reflect_symm he₁) (reflect_symm he₂)),rfl⟩
  obtain ⟨rfl,rfl⟩ := hp
  change focus (side U i) _ = i.val at hi
  change focus (side U i) _ = t.val at ht
  rw [hs] at hi ht
  have h₁ : i = j := Subtype.ext (hi.symm.trans hj)
  have h₂ : t = u := Subtype.ext (ht.symm.trans hu)
  subst j u
  rfl

theorem at_most_three (h : valid W) (e : PathIn U) (g : Record U → PathIn U)
    (hg : ∀ z, g z = z.2.2.1 ∨ g z = z.2.2.2)
    (hs : ∀ z w, g z = g w → z.2.2.1 = w.2.2.1 ∨ z.2.2.2 = w.2.2.2) :
    ∑ z ∈ records W, basis (g z) e ≤ if ordinary O e then (3:ℝ) else 0 := by
  have heq (z) : basis (g z) e = if g z = e then (1:ℝ) else 0 := by
    by_cases hh : g z = e <;> simp [basis,hh]
  simp only [heq,sum_boole]
  split
  · have hb := card_le_card_of_injOn (s:=(records W).filter fun z => g z = e)
      (t:=univ) (fun z => side U z.1) (fun _ _ => mem_univ _) (by
        intro z hz w hw he
        obtain ⟨hz,hz'⟩ := mem_filter.mp hz
        obtain ⟨hw,hw'⟩ := mem_filter.mp hw
        exact record_unique W h hz hw he (hs z w (hz'.trans hw'.symm)))
    simp at hb
    exact_mod_cast hb
  next hn =>
    have hn' : ∀ z ∈ records W, g z ≠ e := by
      intro z hz he
      obtain ⟨_,_,_,h₁,h₂⟩ := valid_record W h hz
      subst e
      rcases hg z with h₁'|h₂'
      · exact hn (h₁'.symm ▸ h₁)
      exact hn (h₂'.symm ▸ h₂)
    rw [filter_eq_empty_iff.mpr hn']
    simp

theorem uses_bound (h : valid W) (e : PathIn U) :
    W.uses e ≤ if ordinary O e then (6:ℝ) else 0 := by
  have ht : W.uses e = (∑ z ∈ records W, basis z.2.2.1 e) + ∑ z ∈ records W, basis z.2.2.2 e := by
    rw [← sum_add_distrib]
    simp only [records,sum_sigma,Comparisons.uses,Comparisons.count]
  rw [ht]
  have h₁ := at_most_three W h e (fun z => z.2.2.1) (fun _ => Or.inl rfl)
    (fun _ _ h' => Or.inl h')
  have h₂ := at_most_three W h e (fun z => z.2.2.2) (fun _ => Or.inr rfl)
    (fun _ _ h' => Or.inr h')
  exact (add_le_add h₁ h₂).trans (by split <;> norm_num)

def options (O : Finset ↥U) (i t : ↥U) := univ.filter (compares O i t)

def common (O : Finset ↥U) (k : ℕ) (i t : ↥U) :=
  O.filter fun s => k ≤ (options O i s).card ∧ k ≤ (options O t s).card

theorem from_counts {k c g : ℕ} (hk : 0 < k) (hc : 0 < c) (hg : 0 < g)
    (T : Fin 3 → Finset ↥U) (ht : ∀ j, (T j).card = c)
    (hn : ∀ i ∈ O, ∀ t ∈ T (side U i), g ≤ (common O k i t).card) :
    ∃ W : Comparisons (incidence U) (side U) O,
      W.c = c ∧ W.k = k ∧ W.g = g ∧ valid W := by
  have hw (i t : ↥U) : ∃ V ⊆ options O i t, k ≤ (options O i t).card → V.card = k := by
    by_cases hp : k ≤ (options O i t).card
    · obtain ⟨V,hv,hs⟩ := exists_subset_card_eq hp
      exact ⟨V,hv,fun _ => hs⟩
    exact ⟨∅,empty_subset _,fun h => False.elim (hp h)⟩
  choose V hv hs using hw
  have hm (i t : ↥U) : ∃ S ⊆ common O k i t,
      i ∈ O → t ∈ T (side U i) → S.card = g := by
    by_cases hp : i ∈ O ∧ t ∈ T (side U i)
    · obtain ⟨S,hS,hg'⟩ := exists_subset_card_eq (hn i hp.1 t hp.2)
      exact ⟨S,hS,fun _ _ => hg'⟩
    exact ⟨∅,empty_subset _,fun hi ht' => False.elim (hp ⟨hi,ht'⟩)⟩
  choose S hS hsize using hm
  have h (i t) (p) (hp : p ∈ V i t) := (mem_filter.mp (hv i t hp)).2
  let W : Comparisons (incidence U) (side U) O := {
    c := c, k := k, g := g, hc := hc, hk := hk, hg := hg, centre := T, size := ht
    via := S, links := V
    reach := fun i hi t hmem => hsize i t hi hmem
    many := by
      intro i _ t _ s hmem
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp (hS i t hmem)).2
      exact ⟨hs i s h₁,hs t s h₂⟩
    exchange := by
      intro i t p hp l
      obtain ⟨hr,hi,ht',_⟩ := h i t p hp
      exact reflect_incidence hr hi ht' l }
  exact ⟨W,rfl,rfl,rfl,fun i t p hp => h i t p hp⟩

end RandomTree.Placement
