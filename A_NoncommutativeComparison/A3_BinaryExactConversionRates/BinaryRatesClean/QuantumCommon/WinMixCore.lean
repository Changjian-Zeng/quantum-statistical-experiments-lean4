import QuantumCommon.WinDpiBase

/-! A finite solution ansatz. Zero eigenvalues of the right multiplier
contribute the zero matrix, including the common-kernel case. -/

noncomputable section
namespace QuantumCommon
open Matrix Finset QCert
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000

variable {U W : Type} [Fintype U] [DecidableEq U] [Fintype W]
  {A P : Sq U} {S D E H : Sq W} {v a b : ℝ}

def winMixPart (A P : Sq U) (v a b : ℝ) : Sq U :=
  if a = 0 then 0 else (1 + ((v * (b/a) : ℝ) : ℂ) • A)⁻¹ * P

def winMix (A P : Sq U) (α β : W → ℝ) (E H : W → Sq W) (v : ℝ) : Sq (U × W) :=
  ∑ i, ∑ j, winMixPart A P v (α i) (β j) ⊗ₖ (H j * E i)

omit [Fintype U] in
theorem winMix_pos (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (1 + (t : ℂ) • A).PosDef :=
  PosDef.one.add_posSemidef (hA.smul (show (0:ℂ) ≤ t by exact_mod_cast ht))

theorem winMixPart_eq (hA : A.PosSemidef) (hP : P * P = P)
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a:ℂ) • (winMixPart A P v a b * P) +
      (v:ℂ) • ((b:ℂ) • (A * winMixPart A P v a b)) = (a:ℂ) • P := by
  by_cases h : a = 0
  · simp [winMixPart,h]
  let t := v * (b/a)
  let M := 1 + (t:ℂ) • A
  have hp : M.PosDef := winMix_pos hA (mul_nonneg hv (div_nonneg hb ha))
  have hm : M * (M⁻¹ * P) = P := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (M.isUnit_iff_isUnit_det.mp hp.isUnit),
      Matrix.one_mul]
  have he : (v:ℂ) * b = (a:ℂ) * t := by
    have h₀ : v * b = a * t := by unfold t; field_simp
    exact_mod_cast h₀
  rw [winMixPart, ite_eq_right h]
  change (a:ℂ) • (M⁻¹ * P * P) + (v:ℂ) • ((b:ℂ) • (A * (M⁻¹ * P))) = _
  rw [Matrix.mul_assoc M⁻¹, hP, smul_smul, he, mul_smul, ← smul_add]
  apply congrArg ((a:ℂ) • ·)
  simpa only [M,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul] using hm

theorem winMixPart_tensor (hA : A.PosSemidef) (hP : P * P = P)
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : E * S = (a:ℂ) • E) (hh : D * H = (b:ℂ) • H) :
    (winMixPart A P v a b ⊗ₖ (H * E)) * (P ⊗ₖ S) +
      (v:ℂ) • ((A ⊗ₖ D) * (winMixPart A P v a b ⊗ₖ (H * E))) =
      P ⊗ₖ (H * (E * S)) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_assoc H E, he,
    ← Matrix.mul_assoc D, hh, Matrix.mul_smul, Matrix.smul_mul, kronecker_smul,
    kronecker_smul, kronecker_smul]
  simpa only [add_kronecker, smul_kronecker] using
    congrArg (fun X : Sq U => X ⊗ₖ (H * E)) (winMixPart_eq hA hP hv ha hb)

end QuantumCommon
