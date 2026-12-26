import QuantumCommon.DriftRoot

noncomputable section
namespace QuantumCommon

variable {D : ℝ → ℝ → ℝ → ℝ} {u v x y a b V r ρ R μ M : ℝ}

theorem DriftEquation.stable (h : DriftEquation D V r ρ R μ M) (hμ : 0 < μ)
    (hu : |u-V| ≤ ρ) (hv : |v-V| ≤ ρ) (hx : |x-V| ≤ ρ) (hy : |y-V| ≤ ρ)
    (ha : |a-r| ≤ R) (hb : |b-r| ≤ R) (he : D u v a = 0) (hf : D x y b = 0) :
    |a-b| ≤ M/μ*(|u-x|+|v-y|) := by
  have hc := h.change hu hv hx hy hb
  rw [hf,sub_zero] at hc
  have hs := drift_abs_strong (fun t => h.vertical u v t hu hv) hb ha
  rw [he,zero_sub,abs_neg] at hs
  rw [div_mul_eq_mul_div,le_div_iff₀' hμ]
  exact hs.trans hc

def driftRadius (ρ R μ M : ℝ) : ℝ := min ρ (μ*R/(2*(M+1)))

theorem drift_radius_pos (hρ : 0 < ρ) (hR : 0 < R) (hμ : 0 < μ) (hM : 0 ≤ M) :
    0 < driftRadius ρ R μ M := by unfold driftRadius; positivity

theorem DriftEquation.solution (h : DriftEquation D V r ρ R μ M)
    (hρ : 0 < ρ) (hR : 0 < R) (hμ : 0 < μ) (hM : 0 ≤ M) :
    let δ := driftRadius ρ R μ M
    ∃ z : ℝ → ℝ → ℝ, z V V = r ∧ driftLipschitz V δ (M/μ) z ∧
      ∀ u v, |u-V| ≤ δ → |v-V| ≤ δ → |z u v-r| ≤ R ∧ D u v (z u v) = 0 := by
  intro δ
  have hd : 0 < δ := drift_radius_pos hρ hR hμ hM
  have hd' : δ ≤ ρ := min_le_left _ _
  have hbd : δ*(2*(M+1)) ≤ μ*R := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hex : ∀ u v, ∃ t, |u-V| ≤ δ → |v-V| ≤ δ → |t-r| ≤ R ∧ D u v t = 0 := by
    intro u v
    by_cases hbox : |u-V| ≤ δ ∧ |v-V| ≤ δ
    · obtain ⟨hu,hv⟩ := hbox
      have hs : M*(|u-V|+|v-V|) ≤ μ*R := by
        refine (mul_le_mul_of_nonneg_left (add_le_add hu hv) hM).trans ?_
        linarith only [hd,hbd]
      obtain ⟨t,ht⟩ := h.root hR.le (hu.trans hd') (hv.trans hd') hs
      exact ⟨t,fun _ _ => ht⟩
    · exact ⟨r,fun hu hv => (hbox ⟨hu,hv⟩).elim⟩
  choose z hz using hex
  refine ⟨z,?_,?_,hz⟩
  · have hc : |V-V| ≤ δ := by simpa using hd.le
    have hv := hc.trans hd'
    obtain ⟨hr,he⟩ := hz V V hc hc
    have hs := h.stable hμ hv hv hv hv hr (show |r-r| ≤ R by simpa using hR.le) he h.base
    exact sub_eq_zero.mp (by simpa using hs)
  · intro u v x y hu hv hx hy
    obtain ⟨ha,he⟩ := hz u v hu hv
    obtain ⟨hb,hf⟩ := hz x y hx hy
    exact h.stable hμ (hu.trans hd') (hv.trans hd') (hx.trans hd') (hy.trans hd') ha hb he hf

end QuantumCommon
