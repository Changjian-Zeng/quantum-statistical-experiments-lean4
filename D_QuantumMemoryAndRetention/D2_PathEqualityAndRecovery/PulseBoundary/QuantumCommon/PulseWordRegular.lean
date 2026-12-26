import QuantumCommon.PulseWordTensor
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Hadamard

noncomputable section
namespace QuantumCommon
open Matrix
open scoped Kronecker

variable {ι κ τ ξ : Type} {Λ : Set ℂ}

def pulseRegular (Λ : Set ℂ) (U : ℂ → Matrix ι κ ℂ) : Prop :=
  (∀ i j, AnalyticOnNhd ℂ (fun z => U z i j) Λ) ∧
  (∀ i j, ContinuousOn (fun z => U z i j) (Complex.re ⁻¹' Set.Icc 0 1)) ∧
  ∃ M : ℝ, ∀ z ∈ Complex.re ⁻¹' Set.Icc 0 1, ∀ i j, ‖U z i j‖ ≤ M

theorem pulseRegular.const [Fintype ι] [Fintype κ] (U : Matrix ι κ ℂ) :
    pulseRegular Λ (fun _ => U) := by
  refine ⟨fun _ _ _ _ => analyticAt_const,fun _ _ => continuousOn_const,
    ∑ i, ∑ j, ‖U i j‖,?_⟩
  intro z _ i j
  exact (Finset.single_le_sum (f := fun l => ‖U i l‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun r => ∑ l, ‖U r l‖)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i))

theorem pulseRegular.mul [Fintype κ]
    {U : ℂ → Matrix ι κ ℂ} {V : ℂ → Matrix κ τ ℂ}
    (hU : pulseRegular Λ U) (hV : pulseRegular Λ V) :
    pulseRegular Λ (fun z => U z * V z) := by
  obtain ⟨a,c,M,b⟩ := hU
  obtain ⟨d,e,N,f⟩ := hV
  refine ⟨?_,?_,∑ _ : κ, M*N,?_⟩
  · intro i j z hz
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => (a i l z hz).mul (d l j z hz)
  · intro i j
    simp only [Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun l _ => (c i l).mul (e l j)
  intro z hz i j
  simp only [Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro l _
  rw [norm_mul]
  exact mul_le_mul (b z hz i l) (f z hz l j) (norm_nonneg _)
    ((norm_nonneg _).trans (b z hz i l))

theorem pulseRegular.tensor
    {U : ℂ → Matrix ι κ ℂ} {V : ℂ → Matrix τ ξ ℂ}
    (hU : pulseRegular Λ U) (hV : pulseRegular Λ V) :
    pulseRegular Λ (fun z => U z ⊗ₖ V z) := by
  obtain ⟨a,c,M,b⟩ := hU
  obtain ⟨d,e,N,f⟩ := hV
  refine ⟨?_,?_,M*N,?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ z hz
    exact (a i k z hz).mul (d j l z hz)
  · rintro ⟨i,j⟩ ⟨k,l⟩
    exact (c i k).mul (e j l)
  rintro z hz ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.kronecker_apply,norm_mul]
  exact mul_le_mul (b z hz i k) (f z hz j l) (norm_nonneg _)
    ((norm_nonneg _).trans (b z hz i k))

end QuantumCommon
