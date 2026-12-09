import Graceful.Start

noncomputable section
namespace RandomTree.Prune
open Finset SimpleGraph Function
open scoped Classical
variable {N : ℕ} {G : SimpleGraph (Fin N)} {z b c d e : Fin N}

theorem configurations (hf : Fork G z) :
    ∃ b c d e, G.Adj z b ∧ G.Adj z c ∧ b ≠ c ∧ G.Adj b d ∧ d ≠ z ∧
      ((G.Adj c e ∧ e ≠ z) ∨ (G.Adj z e ∧ e ≠ b ∧ e ≠ c)) := by
  obtain ⟨b,hb,hb',h⟩ := hf
  obtain ⟨d,hd,hd'⟩ := other hb' z
  rcases h with ⟨c,hc,hc',hcb⟩|⟨c,e,hc,hc',he,he',hce⟩
  · obtain ⟨e,he,he'⟩ := other hc' z
    exact ⟨b,c,d,e,hb,hc,hcb.symm,hd,hd',Or.inl ⟨he,he'⟩⟩
  exact ⟨b,c,d,e,hb,hc,fun eq => by subst c;omega,hd,hd',
    Or.inr ⟨he,fun eq => by subst e;omega,hce.symm⟩⟩

theorem initial (ht : G.IsTree) (hf : Fork G z) (hn : 8 ≤ N) :
    Nonempty (Start G z) := by
  obtain ⟨R⟩ := rooted ht z
  obtain ⟨b,c,d,e,hb,hc,hbc,hd,hdz,h⟩ := configurations hf
  have hdc : d ≠ c := fun eq => hb.ne ((R.first hc).symm.trans
    (by rw [← eq];exact R.next hb hd hdz))
  have hne : e ≠ z ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d ∧ Near G 2 z e := by
    rcases h with ⟨he,he'⟩|⟨he,heb,hec⟩
    · have hpe := R.next hc he he'
      exact ⟨he',fun eq => hc.ne ((R.first hb).symm.trans (by rwa [← eq])),
        he.ne.symm,fun eq => hbc ((R.next hb hd hdz).symm.trans (by rwa [← eq])),
        ((Near.refl _).append hc).append he⟩
    exact ⟨he.ne.symm,heb,hec,fun eq => hb.ne ((R.first he).symm.trans
      (by rw [eq];exact R.next hb hd hdz)),(Near.refl _).append he⟩
  obtain ⟨hez,heb,hec,hed,hne⟩ := hne
  let A : Finset (Fin N) := {z,b,c,d,e}
  have ha : ∀ v ∈ A, Near G 2 z v := by
    intro v hv
    simp only [A,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact Near.refl _
    · exact (Near.refl _).append hb
    · exact (Near.refl _).append hc
    · exact ((Near.refl _).append hb).append hd
    exact hne
  have hz : z ∈ A := by simp [A]
  have hb' : b ∈ A := by simp [A]
  have hc' : c ∈ A := by simp [A]
  have hd' : d ∈ A := by simp [A]
  have he' : e ∈ A := by simp [A]
  suffices ∃ p : ℕ, (p = 1 ∨ p = 2) ∧ ((p = 1 ∧ G.Adj c e) ∨ (p = 2 ∧ G.Adj z e)) by
    obtain ⟨p,hp,hp'⟩ := this
    let f : Fin N → Fin N := fun v =>
      if v = z then ⟨0,by omega⟩ else
      if v = b then ⟨if p = 1 then N-1 else N-2,by split <;> omega⟩ else
      if v = c then ⟨if p = 1 then N-2 else N-1,by split <;> omega⟩ else
      if v = d then ⟨if p = 1 then 3 else 2,by split <;> omega⟩ else
      ⟨if p = 1 then 1 else N-3,by split <;> omega⟩
    have fz : (f z).val = 0 := by simp [f]
    have fb : (f b).val = if p = 1 then N-1 else N-2 := by simp [f,hb.ne.symm]
    have fc : (f c).val = if p = 1 then N-2 else N-1 := by simp [f,hc.ne.symm,hbc.symm]
    have fd : (f d).val = if p = 1 then 3 else 2 := by simp [f,hdz,hd.ne.symm,hdc]
    have fe : (f e).val = if p = 1 then 1 else N-3 := by simp [f,hez,heb,hec,hed]
    refine start_of_cover ht hn hp A f hz fz ha (small5 _ _ _ _ _) ?_ ?_
    · simp only [used,A,image_insert,image_singleton,fz,fb,fc,fd,fe,slots]
      split <;> simp [Finset.insert_comm]
    rw [topFour,insert_subset_iff,insert_subset_iff,insert_subset_iff,singleton_subset_iff]
    have bd : N-4 ∈ lengths G A f := in_lengths hb' hd' hd (by
      unfold distLabel;rw [fb,fd];split <;> omega)
    rcases hp' with ⟨h₁,he⟩|⟨h₂,he⟩
    · refine ⟨in_lengths hz hb' hb ?_,in_lengths hz hc' hc ?_,in_lengths hc' he' he ?_,bd⟩ <;>
        unfold distLabel <;> simp only [fz,fb,fc,fe,if_pos h₁] <;> omega
    have h₂' : p ≠ 1 := by omega
    refine ⟨in_lengths hz hc' hc ?_,in_lengths hz hb' hb ?_,in_lengths hz he' he ?_,bd⟩ <;>
      unfold distLabel <;> simp only [fz,fb,fc,fe,if_neg h₂'] <;> omega
  rcases h with ⟨he,_⟩|⟨he,_⟩
  · exact ⟨1,Or.inl rfl,Or.inl ⟨rfl,he⟩⟩
  exact ⟨2,Or.inr rfl,Or.inr ⟨rfl,he⟩⟩

end RandomTree.Prune
