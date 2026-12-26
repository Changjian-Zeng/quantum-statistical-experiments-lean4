import QuantumCommon.DriftSlope

noncomputable section
namespace QuantumCommon

/-- A stationary equation on a local rectangle. The function D may be
    multiplied by positive factors before taking its partial derivatives. -/
structure DriftEquation (D : ℝ → ℝ → ℝ → ℝ) (V r ρ R μ M : ℝ) : Prop where
  base : D V V r = 0
  vertical : ∀ u v t, |u-V| ≤ ρ → |v-V| ≤ ρ → |t-r| ≤ R →
    ∃ d, HasDerivAt (D u v) d t ∧ μ ≤ d
  first : ∀ u v t, |u-V| ≤ ρ → |v-V| ≤ ρ → |t-r| ≤ R →
    ∃ d, HasDerivAt (fun a => D a v t) d u ∧ |d| ≤ M
  second : ∀ u v t, |u-V| ≤ ρ → |v-V| ≤ ρ → |t-r| ≤ R →
    ∃ d, HasDerivAt (fun a => D u a t) d v ∧ |d| ≤ M

variable {D : ℝ → ℝ → ℝ → ℝ} {u v x y t V r ρ R μ M : ℝ}

theorem DriftEquation.change (h : DriftEquation D V r ρ R μ M)
    (hu : |u-V| ≤ ρ) (hv : |v-V| ≤ ρ) (hx : |x-V| ≤ ρ) (hy : |y-V| ≤ ρ)
    (ht : |t-r| ≤ R) :
    |D u v t - D x y t| ≤ M*(|u-x|+|v-y|) := by
  rw [mul_add]
  exact (abs_sub_le _ (D x v t) _).trans (add_le_add
    (drift_abs_lip (f := fun a => D a v t) (fun a ha => h.first a v t ha hv ht) hu hx)
    (drift_abs_lip (f := fun a => D x a t) (fun a ha => h.second x a t hx ha ht) hv hy))

theorem DriftEquation.root (h : DriftEquation D V r ρ R μ M)
    (hR : 0 ≤ R) (hu : |u-V| ≤ ρ) (hv : |v-V| ≤ ρ)
    (hsmall : M*(|u-V|+|v-V|) ≤ μ*R) :
    ∃ t, |t-r| ≤ R ∧ D u v t = 0 := by
  have hc : |V-V| ≤ ρ := by simpa using (abs_nonneg _).trans hu
  have hr : |r-r| ≤ R := by simpa
  have hl : |r-R-r| ≤ R := abs_le.mpr ⟨by linarith,by linarith⟩
  have hh : |r+R-r| ≤ R := abs_le.mpr ⟨by linarith,by linarith⟩
  have he := (h.change hu hv hc hc hr).trans hsmall
  rw [h.base,sub_zero,abs_le] at he
  have hd := fun a => h.vertical u v a hu hv
  have h₁ := drift_strong hd hl hr (by linarith)
  have h₂ := drift_strong hd hr hh (by linarith)
  have hf : ContinuousOn (D u v) (Set.Icc (r-R) (r+R)) := by
    intro a ha
    obtain ⟨_,ha',_⟩ := hd a (drift_between hl hh ha)
    exact ha'.continuousAt.continuousWithinAt
  obtain ⟨t,ht,he'⟩ := intermediate_value_Icc (by linarith) hf
    (show (0:ℝ) ∈ Set.Icc (D u v (r-R)) (D u v (r+R)) from
      ⟨by linarith only [h₁,he.2],by linarith only [h₂,he.1]⟩)
  exact ⟨t,drift_between hl hh ht,he'⟩

end QuantumCommon
