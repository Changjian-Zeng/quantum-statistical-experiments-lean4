import QuantumCommon.PulseWordRegular
import QuantumCommon.PulseRecoverFamily
import QuantumCommon.PulseReturnInner

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory Complex.HadamardThreeLines
open scoped MatrixOrder ComplexOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Λ : Set ℂ} {U : ℂ → Matrix ι ι ℂ} {J : ℂ → Matrix κ κ ℂ}

theorem pulse_family_regular (K : CPTPMap ι κ) (R : Matrix ι ι ℂ)
    (hU : pulseRegular Λ U) (hJ : pulseRegular Λ J) :
    (∀ i j k, AnalyticOnNhd ℂ (fun z => pulseFamily K R U J z i j k) Λ) ∧
    (∀ i j k, ContinuousOn (fun z => pulseFamily K R U J z i j k)
      (verticalClosedStrip 0 1)) ∧
    (∃ M : ℝ, ∀ z ∈ verticalClosedStrip 0 1,
      (pulseInner (pulseFamily K R U J z) (pulseFamily K R U J z)).re ≤ M) := by
  have h (i : Fin K.krausLen) : pulseRegular Λ (fun z => pulseFamily K R U J z i) :=
    ((hJ.mul (pulseRegular.const (K.kraus i))).mul hU).mul (pulseRegular.const (CFC.sqrt R))
  refine ⟨fun i => (h i).1,fun i => (h i).2.1,?_⟩
  choose M hM using fun i => (h i).2.2
  refine ⟨∑ i, ∑ _ : κ, ∑ _ : ι, M i * M i,?_⟩
  intro z hz
  simp only [pulseInner,Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun k _ => ?_
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_star]
  exact mul_le_mul (hM i z hz j k) (hM i z hz j k) (norm_nonneg _)
    ((norm_nonneg _).trans (hM i z hz j k))

end QuantumCommon
