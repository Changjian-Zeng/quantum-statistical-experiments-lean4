import QuantumCommon.ParallelLower

/-! A tensor-power common substate. The two relative quadratic forms may
have different values, and the trial state may be singular. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {A B Z : QCert.Sq I}

theorem tensor_form_trace (ha : A.PosDef) (hz : Z.PosSemidef) (n : ℕ) :
    (tpow Z n * (tpow A n)⁻¹ * tpow Z n).trace.re = (Z*A⁻¹*Z).trace.re ^ n := by
  have h := ha.posSemidef.inv.mul_mul_conjTranspose_same Z
  rw [hz.1.eq] at h
  rw [tpow_inv ha, ← tpow_mul, ← tpow_mul, tpow_trace_re h]

/-- The inverse of the sum of the two tensorized quadratic forms is
a lower bound on the common mass for every length, including zero. -/
theorem tensor_lower_asymmetric (ha : A.PosDef) (hb : B.PosDef) (hz : Z.PosSemidef)
    (ht : Z.trace = 1) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : (Z*A⁻¹*Z).trace.re = p⁻¹) (hy : (Z*B⁻¹*Z).trace.re = q⁻¹) (n : ℕ) :
    ∃ L : Sq (IxPow I n), L.PosSemidef ∧ (tpow A n-L).PosSemidef ∧
      (tpow B n-L).PosSemidef ∧ ((p⁻¹)^n + (q⁻¹)^n)⁻¹ ≤ L.trace.re := by
  let u := (p⁻¹)^n + (q⁻¹)^n
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨L,hL,hA,hB,h⟩ :=
    parallel_lower (tpow_pd ha n) (tpow_pd hb n) (tpow_psd hz n)
      (by rw [tpow_trace, ht, one_pow]) u⁻¹
  rw [tensor_form_trace ha hz, tensor_form_trace hb hz, hx, hy] at h
  change 2*u⁻¹ - (u⁻¹)^2*u ≤ L.trace.re at h
  rw [sq, mul_assoc, inv_mul_cancel₀ hu.ne', mul_one, two_mul, add_sub_cancel_right] at h
  exact ⟨L,hL,hA,hB,h⟩

theorem tensor_lower (ha : A.PosDef) (hb : B.PosDef) (hz : Z.PosSemidef)
    (ht : Z.trace = 1) {p : ℝ} (hp : 0 < p)
    (hx : (Z*A⁻¹*Z).trace.re = p⁻¹) (hy : (Z*B⁻¹*Z).trace.re = p⁻¹) (n : ℕ) :
    ∃ L : Sq (IxPow I n), L.PosSemidef ∧ (tpow A n-L).PosSemidef ∧
      (tpow B n-L).PosSemidef ∧ p^n / 2 ≤ L.trace.re := by
  obtain ⟨L,hL,hA,hB,h⟩ := tensor_lower_asymmetric ha hb hz ht hp hp hx hy n
  rw [inv_pow, ← two_mul, _root_.mul_inv_rev, inv_inv, ← div_eq_mul_inv] at h
  exact ⟨L,hL,hA,hB,h⟩

end QuantumCommon

