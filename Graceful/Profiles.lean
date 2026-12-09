import Graceful.Switches
import Mathlib.Tactic.FinCases

noncomputable section
namespace RandomTree
open Finset Slot
open scoped Classical
variable {N : ℕ}

def part : Slot N → Fin 3
  | parent _ => 0
  | pos _ => 1
  | diff _ => 2

def quota (l : ℕ) (j : Fin 3) := if j = 0 then l else 2*l
def group (S : Finset (Slot N)) (j : Fin 3) := S.filter (fun s => part s = j)
def bag (S : Finset (Slot N)) : Bag N := ∑ s ∈ S, unitSlot s
def profile (S : Finset (Slot N)) (j : Fin 3) := (group S j).card

theorem bag_apply (S : Finset (Slot N)) (s : Slot N) :
    bag S s = if s ∈ S then 1 else 0 := by
  simp only [bag,sum_apply,unitSlot,sum_ite_eq']

theorem bag_of_disjoint {S T : Finset (Slot N)} (h : Disjoint S T) :
    bag (S ∪ T) = bag S + bag T := sum_union h

theorem group_profile (S : Finset (Slot N)) :
    profile S 0 + profile S 1 + profile S 2 = S.card := by
  simp only [profile,group,card_filter,← sum_add_distrib]
  refine Eq.trans (b:=∑ _ ∈ S, (1:ℕ)) ?_ (by simp)
  apply sum_congr rfl
  intro s _
  cases s <;> simp [part]

theorem bag_groups (S : Finset (Slot N)) : ∑ j, bag (group S j) = bag S := by
  funext s
  rw [sum_apply]
  simp only [bag_apply,group,mem_filter]
  by_cases h : s ∈ S <;> simp [h]

theorem profile_bag {S U : Finset (Slot N)} (hs : S ⊆ U) (j : Fin 3) :
    (∑ s ∈ group U j, bag S s) = profile S j := by
  simp only [bag_apply,← card_filter,profile]
  have he : (group U j).filter (fun s => s ∈ S) = group S j := by
    ext s
    simp only [group,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩⟩
  rw [he]

theorem one_profile {s : Slot N} {U : Finset (Slot N)} (h : s ∈ U) (j : Fin 3) :
    (∑ r ∈ group U j, unitSlot s r) = if part s = j then 1 else 0 := by
  simp only [unitSlot,sum_ite_eq,group,mem_filter,h,true_and]

theorem Tiled.shape {B : Bag N} (h : Tiled B) (U : Finset (Slot N))
    (hs : ∀ s, 0 < B s → s ∈ U) :
    ∃ l, ∀ j : Fin 3, (∑ s ∈ group U j, B s) = quota l j := by
  induction h with
  | empty => exact ⟨0,by simp [quota]⟩
  | @add H K _ _ ih ik =>
    obtain ⟨u,hu⟩ := ih (fun s h => hs s (by rw [Pi.add_apply];omega))
    obtain ⟨v,hv⟩ := ik (fun s h => hs s (by rw [Pi.add_apply];omega))
    refine ⟨u+v,?_⟩
    intro j
    simp only [Pi.add_apply,sum_add_distrib,hu,hv,quota]
    split <;> omega
  | path a x y =>
    have ha : parent a ∈ U := hs _ (by simp [pathBag,unitSlot])
    have hx : pos x ∈ U := hs _ (by simp [pathBag,unitSlot])
    have hy : pos y ∈ U := hs _ (by simp [pathBag,unitSlot])
    have hd : diff (distLabel a x) ∈ U := hs _ (by simp [pathBag,unitSlot])
    have he : diff (distLabel x y) ∈ U := hs _ (by simp [pathBag,unitSlot])
    refine ⟨1,?_⟩
    intro j
    simp only [pathBag,Pi.add_apply,sum_add_distrib,one_profile ha,one_profile hx,
      one_profile hy,one_profile hd,one_profile he]
    simp only [part]
    fin_cases j <;> rfl

theorem Tiled.balance {W B : Finset (Slot N)} (h : Tiled (bag W + bag B))
    {t l : ℕ} (hw : ∀ j, profile W j = quota t j) (hb : B.card = 5*l) :
    ∀ j, profile B j = quota l j := by
  have hs (s) (he : 0 < (bag W + bag B) s) : s ∈ W ∪ B := by
    simp only [Pi.add_apply,bag_apply] at he
    by_contra hn
    have hh := not_or.mp (mt mem_union.mpr hn)
    simp [hh.1,hh.2] at he
  obtain ⟨k,hk⟩ := h.shape (W ∪ B) hs
  have hj (j : Fin 3) : quota t j + profile B j = quota k j := by
    have := hk j
    simp only [Pi.add_apply,sum_add_distrib,profile_bag (subset_union_left (s₁:=W) (s₂:=B)),
      profile_bag (subset_union_right (s₁:=W) (s₂:=B)),hw] at this
    exact this
  have eq : k = t + l := by
    have h0 := hj 0
    have h1 := hj 1
    have h2 := hj 2
    simp [quota] at h0 h1 h2
    have := group_profile B
    omega
  intro j
  have := hj j
  rw [eq] at this
  unfold quota at *
  split <;> split_ifs at this <;> omega

end RandomTree
