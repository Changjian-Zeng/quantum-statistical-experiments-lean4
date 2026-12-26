import QuantumCommon.DriftCut

noncomputable section
namespace QuantumCommon

theorem drift_region {p q c s u v a b ℓ V r : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (htie : arcTie p q c s u v ℓ a b r) (hV : V = bandLevel p q s a b r ℓ) :
    ContDiffAt ℝ 2 (fun X : ℝ × ℝ × ℝ => arcCut p X.2.2 X.1) (V,V,r) ∧
    ContDiffAt ℝ 2 (fun X : ℝ × ℝ × ℝ => arcCut q X.2.2 X.2.1) (V,V,r) ∧
    phaseDeficit c s (arcCut p r V) (arcCut q r V) = 0 ∧
    ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∀ d z t f : ℝ, 0 ≤ d → d+|z-r| < R →
    d/4 ≤ V-t → V-t ≤ 4*d → d/4 ≤ V-f → V-f ≤ 4*d →
      z < 1/2 ∧ (arcCut p z t,arcCut q z f) ∈ phaseRegion c s η := by
  subst V
  have hw := arc_quadratic hp hp' hq hq' hc hs hu htie
  have h₀ := hw.1
  have h := htie
  obtain ⟨hu₀,_,_,_,hy,_,_,_,hr,hr',_⟩ := h
  refine ⟨drift_cut (g := fun X => X.1) hp hp' hr hr' (by fun_prop),
    drift_cut (g := fun X => X.2.1) hq hq' hr hr' (by fun_prop),?_,
    arcRange p q c s u v r/2,2*arcDepth c s u v,by positivity,
    mul_pos (by norm_num) (arc_depth_pos hc hu₀ hy),?_⟩
  · let V := bandLevel p q s a b r ℓ
    obtain ⟨_,hl,hu'⟩ := drift_including_contact (t := V) (f := V)
      (z := r) (d := 0) hp hp' hq hq' hc hs hu htie le_rfl
      (by simpa) (by simp [V]) (by simp [V]) (by simp [V]) (by simp [V])
    simpa using le_antisymm (by simpa using hu' :
      phaseDeficit c s (arcCut p r V) (arcCut q r V) ≤ 0) (by simpa using hl)
  · intro d z t f hd hbox ht ht' hf hf'
    have hh := hw.2.2.2 d z t f hd (by linarith only [h₀,hbox]) ht ht' hf hf'
    exact ⟨hh.2.1,(drift_including_contact hp hp' hq hq' hc hs hu htie hd
      (by linarith only [hbox]) ht ht' hf hf').1⟩

end QuantumCommon
