import QuantumCommon.PulseReturnFrame
import BlockDiagMemory.Basic

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype τ] [DecidableEq τ]
    {A C : Matrix ι ι ℂ} {B D : Matrix κ κ ℂ} {r : ℝ}

theorem pulse_mean_data (K : CPTPMap ι κ)
    (ha : A.PosDef) (hc : C.PosDef) (hb : B.PosDef) (hd : D.PosDef)
    (h₀ : K.apply A = B) (h₁ : K.apply C = D) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    K.apply (pulseMean A C r) ≤ pulseMean B D r := by
  apply Matrix.le_iff.mpr
  refine hasMean_data K.toLinearMap (fun _ hx => K.apply_posSemidef hx)
    (pulse_has_mean ha hc r) ?_ hr
  change HasMean (K.apply A) (K.apply C) r _
  rw [h₀,h₁]
  exact pulse_has_mean hb hd r

theorem pulse_mean_tensor_data (K : CPTPMap (ι × τ) (κ × τ))
    {S T N : Matrix τ τ ℂ}
    (ha : A.PosDef) (hc : C.PosDef) (hb : B.PosDef) (hd : D.PosDef)
    (hm : HasMean S T r N)
    (h₀ : K.apply (A ⊗ₖ S) = B ⊗ₖ S) (h₁ : K.apply (C ⊗ₖ T) = D ⊗ₖ T)
    (hr : r ∈ Set.Icc (0:ℝ) 1) :
    K.apply (pulseMean A C r ⊗ₖ N) ≤ pulseMean B D r ⊗ₖ N := by
  apply Matrix.le_iff.mpr
  refine hasMean_data K.toLinearMap (fun _ hx => K.apply_posSemidef hx)
    (hasMean_tensor (pulse_has_mean ha hc r) hm) ?_ hr
  change HasMean (K.apply (A ⊗ₖ S)) (K.apply (C ⊗ₖ T)) r _
  rw [h₀,h₁]
  exact hasMean_tensor (pulse_has_mean hb hd r) hm

end QuantumCommon
