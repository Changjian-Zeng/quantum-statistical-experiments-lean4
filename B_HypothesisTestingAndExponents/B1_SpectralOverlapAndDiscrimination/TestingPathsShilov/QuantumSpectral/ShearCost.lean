import QuantumSpectral.ShearApprox
import QuantumSpectral.FiniteBernstein
import QuantumSpectral.PhaseZeros
import QuantumSpectral.ShearInside

/-! The loss lower bound uses one block, even with adaptive weights. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

theorem single_block_loss {k : ℕ} (hk : 0 < k) (p : Fin k → Circle)
    (w : Fin k → ℝ) (hw : Prior w) {t : ℝ} (ht : 0 ≤ t)
    (h : MixedDom (shearFamily ∘ p) (t • (1 : Space 2)) (2^18*k^2) w) :
    1/((2:ℝ)^19*k^2) ≤ 1-t := by
  obtain ⟨f,hf,v,b⟩ := phase_zeros hk p
  obtain ⟨q,hq,h0,hu⟩ := polynomial_separation hk p f hf v b
  rw [MixedDom, scalar_word,power_unit] at h
  apply shear_rate_of_uniform hk p w hw ht h q hq h0
  intro z
  have e : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  simp only [rowJet,Nat.choose_zero_right,Nat.cast_one,mul_one,Nat.sub_zero]
  exact (hu z).trans (by linarith only [e])

theorem finite_loss {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t)
    (h : Supports k shearFamily (t • (1 : Space 2))) :
    1/((2:ℝ)^19*k^2) ≤ 1-t := by
  obtain ⟨p,w,hw,dom⟩ := h
  exact single_block_loss hk p w hw ht (dom _)

theorem scaled_support (k : ℕ) (t : ℝ) :
    Supports k shearState (((2/3:ℝ)*t) • white) ↔
    Supports k shearFamily (t • (1 : Space 2)) :=
  exists_congr fun p => state_scaled p t

theorem normalized_loss {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t)
    (h : Supports k shearState (((2/3:ℝ)*t) • white)) :
    1/((2:ℝ)^19*k^2) ≤ 1-t :=
  finite_loss hk ht ((scaled_support k t).mp h)

end QuantumSpectral