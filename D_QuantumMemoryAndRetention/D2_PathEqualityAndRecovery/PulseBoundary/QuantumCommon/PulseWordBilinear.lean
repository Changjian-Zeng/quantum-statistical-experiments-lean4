import QuantumCommon.PulseWordTensor
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.LinearAlgebra.Matrix.Bilinear

noncomputable section
namespace QuantumCommon
open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

theorem pulse_word_bilinear
    {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (b : E →ₗ[ℝ] F →ₗ[ℝ] G)
    {X : ℝ → E} {Y : ℝ → F} {x : E} {y : F}
    (dx : HasDerivAt X x 0) (dy : HasDerivAt Y y 0) :
    HasDerivAt (fun t => b (X t) (Y t)) (b x (Y 0) + b (X 0) y) 0 := by
  exact (b.toContinuousBilinearMap.hasFDerivAt.comp_hasDerivAt 0 dx).clm_apply dy

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

omit [DecidableEq ι] in
theorem pulse_word_deriv_mul
    {X : ℝ → Matrix ι κ ℂ} {Y : ℝ → Matrix κ τ ℂ}
    {x : Matrix ι κ ℂ} {y : Matrix κ τ ℂ}
    (dx : HasDerivAt X x 0) (dy : HasDerivAt Y y 0) :
    HasDerivAt (fun t => X t * Y t) (x * Y 0 + X 0 * y) 0 := by
  have h := pulse_word_bilinear (E := Matrix ι κ ℂ) (F := Matrix κ τ ℂ) (G := Matrix ι τ ℂ)
    (mulLinearMap (l:=ι) (m:=κ) (n:=τ) (A:=ℂ) ℝ) dx dy
  exact h

theorem pulse_word_deriv_tensor
    {X : ℝ → Matrix ι ι ℂ} {W : ℝ → Matrix τ τ ℂ}
    {x : Matrix ι ι ℂ} {D : Matrix τ τ ℂ}
    (dx : HasDerivAt X x 0) (dw : HasDerivAt W D 0) :
    HasDerivAt (fun t => X t ⊗ₖ W t) (x ⊗ₖ W 0 + X 0 ⊗ₖ D) 0 := by
  have h := pulse_word_bilinear (E := Matrix ι ι ℂ) (F := Matrix τ τ ℂ)
    (G := Matrix (ι × τ) (ι × τ) ℂ) (Matrix.kroneckerBilinear (R := ℝ) (l:=ι) (m:=ι) (n:=τ) (p:=τ) (α:=ℂ)) dx dw
  exact h

end QuantumCommon
