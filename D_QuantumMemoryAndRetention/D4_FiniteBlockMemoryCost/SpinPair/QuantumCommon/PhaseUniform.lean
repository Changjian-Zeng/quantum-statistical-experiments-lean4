import QuantumCommon.PhaseProfile

noncomputable section
namespace QuantumCommon
open Real

variable {c s a : ℝ}

private theorem profile_at (hc : 0 < c) (hs : 0 < s) (ha : 0 < a)
    {p : ℝ × ℝ} (hp : p ∈ phaseRegion c s a) :
    0 < phaseProfile c s p.1 p.2 ∧
    ContinuousAt (fun q : ℝ × ℝ => phaseProfile c s q.1 q.2) p ∧
    ContinuousAt (fun q : ℝ × ℝ => phaseErrorScale c s q.1 q.2) p := by
  obtain ⟨ho,hd,hr,h₁,h₂⟩ := phase_region_root hc hs ha (x := p.1) (y := p.2) hp
  have hroot : ContinuousAt (fun q : ℝ × ℝ => phaseRoot c s q.1 q.2) p := by
    unfold phaseRoot
    refine ContinuousAt.div₀ ?_ ?_ ?_
    · fun_prop
    · unfold phaseOffset phaseDeficit; fun_prop
    · exact hd.ne'
  refine ⟨div_pos (mul_pos hr (sqrt_pos.mpr ho)) (mul_pos h₁ h₂),?_,?_⟩
  · unfold phaseProfile
    refine ContinuousAt.div₀ ?_ ?_ ?_
    · exact hroot.mul (by unfold phaseOffset phaseDeficit; fun_prop)
    · exact (continuousAt_const.add (continuousAt_const.mul hroot)).mul
        (continuousAt_const.sub (continuousAt_const.mul hroot))
    · exact (mul_pos h₁ h₂).ne'
  · have hx := ((continuousAt_const (y := s)).mul hroot).div
      ((continuousAt_const (y := c)).add ((continuousAt_const (y := s)).mul hroot)) h₁.ne'
    have hy := (((continuousAt_const (y := c)).mul hroot).neg).div
      ((continuousAt_const (y := s)).sub ((continuousAt_const (y := c)).mul hroot)) h₂.ne'
    have hC : Continuous phaseCubic := by unfold phaseCubic; fun_prop
    unfold phaseErrorScale
    exact ((continuousAt_const.sub continuousAt_snd).mul (hC.continuousAt.comp hx)).add
      (continuousAt_snd.mul (hC.continuousAt.comp hy))

private theorem phase_extrema {S : Set (ℝ × ℝ)} {F G D : ℝ × ℝ → ℝ}
    (hS : IsCompact S) (h : S.Nonempty) (hf : ∀ p ∈ S, 0 < F p)
    (hF : ContinuousOn F S) (hG : ContinuousOn G S) (hD : ContinuousOn D S) :
    ∃ l u : ℝ, 0 < l ∧ 1 ≤ u ∧ ∀ p ∈ S, l ≤ F p ∧ F p ≤ u ∧ G p ≤ u ∧ D p ≤ u := by
  obtain ⟨p,hp,hp'⟩ := hS.exists_isMinOn h hF
  have hm : ContinuousOn (fun q => max (F q) (max (G q) (D q))) S := hF.sup (hG.sup hD)
  obtain ⟨q,_,hq⟩ := hS.exists_isMaxOn h hm
  refine ⟨F p, max 1 (max (F q) (max (G q) (D q))), hf p hp,
    le_max_left _ _, fun z hz => ⟨hp' hz,?_⟩⟩
  have ht : max (F z) (max (G z) (D z)) ≤ max 1 (max (F q) (max (G q) (D q))) :=
    (hq hz).trans (le_max_right 1 _)
  rw [max_le_iff, max_le_iff] at ht
  exact ht

theorem phase_profile_uniform (hc : 0 < c) (hs : 0 < s) (ha : 0 < a) :
    ∃ l u : ℝ, 0 < l ∧ 1 ≤ u ∧ ∀ x y : ℝ, (x,y) ∈ phaseRegion c s a →
      l ≤ phaseProfile c s x y ∧ phaseProfile c s x y ≤ u ∧
      phaseErrorScale c s x y ≤ u ∧ phaseDeficit c s x y ≤ u := by
  let S := phaseRegion c s a
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1,1,one_pos,le_rfl,fun x y hp => False.elim (by change (x,y) ∈ S at hp; simp [h] at hp)⟩
  let F (p : ℝ × ℝ) := phaseProfile c s p.1 p.2
  let G (p : ℝ × ℝ) := phaseErrorScale c s p.1 p.2
  let D (p : ℝ × ℝ) := phaseDeficit c s p.1 p.2
  have hF : ContinuousOn F S := fun _ hp => (profile_at hc hs ha hp).2.1.continuousWithinAt
  have hG : ContinuousOn G S := fun _ hp => (profile_at hc hs ha hp).2.2.continuousWithinAt
  have hD : ContinuousOn D S := by unfold D phaseDeficit; fun_prop
  have hS := phase_region_compact c s a
  obtain ⟨l,u,hl,hu,hl'⟩ := phase_extrema hS h (fun _ hp => (profile_at hc hs ha hp).1) hF hG hD
  exact ⟨l,u,hl,hu,fun x y => hl' (x,y)⟩

end QuantumCommon
