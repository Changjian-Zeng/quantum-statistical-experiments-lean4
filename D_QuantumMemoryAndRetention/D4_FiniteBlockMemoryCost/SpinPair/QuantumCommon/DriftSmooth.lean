import QuantumCommon.DriftLocal
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace QuantumCommon
open Real

def driftContinuous (F : ℝ → ℝ → ℝ → ℝ) (V r : ℝ) : Prop :=
  ContinuousAt (fun x : ℝ × ℝ × ℝ => F x.1 x.2.1 x.2.2) (V,V,r)

structure DriftSmooth (G D H P Q : ℝ → ℝ → ℝ → ℝ) (V r R : ℝ) : Prop where
  gradient : ∀ t f z, |t-V| ≤ R → |f-V| ≤ R → |z-r| ≤ R →
    HasDerivAt (G t f) (D t f z) z
  vertical : ∀ t f z, |t-V| ≤ R → |f-V| ≤ R → |z-r| ≤ R →
    HasDerivAt (D t f) (H t f z) z
  first : ∀ t f z, |t-V| ≤ R → |f-V| ≤ R → |z-r| ≤ R →
    HasDerivAt (fun a => D a f z) (P t f z) t
  second : ∀ t f z, |t-V| ≤ R → |f-V| ≤ R → |z-r| ≤ R →
    HasDerivAt (fun a => D t a z) (Q t f z) f
  contH : driftContinuous H V r
  contP : driftContinuous P V r
  contQ : driftContinuous Q V r

variable {G D H P Q : ℝ → ℝ → ℝ → ℝ} {V r R ε : ℝ}

theorem driftContinuous.box (h : driftContinuous H V r) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t f z, |t-V| ≤ δ → |f-V| ≤ δ → |z-r| ≤ δ →
      |H t f z - H V V r| < ε := by
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp h ε hε
  refine ⟨δ/2,by positivity,?_⟩
  intro t f z ht hf hz
  rw [← Real.dist_eq]
  apply hh (x := (t,f,z))
  simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem DriftSmooth.contact (h : DriftSmooth G D H P Q V r R)
    (hR : 0 < R) (hε : 0 < ε)
    (hg : ∀ z, |z-r| ≤ R → ε*(z-r)^2 ≤ G V V z - G V V r) :
    D V V r = 0 ∧ ε ≤ H V V r := by
  have hv : |V-V| ≤ R := by simpa using hR.le
  have hr : |r-r| ≤ R := by simpa using hR.le
  have hm : IsLocalMin (G V V) r := by
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨R,hR,?_⟩
    intro z hz
    rw [Real.dist_eq] at hz
    exact sub_nonneg.mp (le_trans (by positivity) (hg z hz.le))
  have he := hm.hasDerivAt_eq_zero (h.gradient V V r hv hv hr)
  refine ⟨he,?_⟩
  obtain ⟨δ,hδ,hs⟩ := h.contH.box hε
  let d := min δ R
  have hd : 0 < d := lt_min hδ hR
  have h₁ : d ≤ R := min_le_right _ _
  have h₂ : |r+d-r| ≤ d := by rw [add_sub_cancel_left,abs_of_pos hd]
  have h₃ : |V-V| ≤ δ := by simpa using hδ.le
  have hs' (t) (ht : |t-r| ≤ d) : ∃ a, HasDerivAt (D V V) a t ∧
      H V V r-ε ≤ a ∧ a ≤ H V V r+ε := by
    have hx := abs_lt.mp (hs V V t h₃ h₃ (ht.trans (min_le_left _ _)))
    exact ⟨_,h.vertical V V t hv hv (ht.trans h₁),by linarith,by linarith⟩
  have hu := (drift_quadratic_both (G := G V V)
    (show |r-r| ≤ d by simpa using hd.le) h₂
    (fun t ht => h.gradient V V t hv hv (ht.trans h₁)) hs' he).2
  have he' := (hg _ (h₂.trans h₁)).trans hu
  rw [add_sub_cancel_left] at he'
  linarith only [(mul_le_mul_iff_left₀ (pow_pos hd 2)).mp he']

end QuantumCommon
