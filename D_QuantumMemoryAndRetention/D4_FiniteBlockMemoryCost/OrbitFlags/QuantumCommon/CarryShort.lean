import QuantumCommon.OrderLoss

/-! When a shorted row has strictly smaller trace than its original row. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  {X Y : Matrix ι ι ℂ} {V F : Matrix ι τ ℂ}

private theorem carry_trace_strict (h : Y ≤ X) (hne : Y ≠ X) : Y.trace.re < X.trace.re := by
  have hp := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)
  have ht : (X - Y).trace ≠ 0 := by
    intro hz
    obtain ⟨A, ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
    rw [Matrix.star_eq_conjTranspose] at ha
    rw [ha, trace_conjTranspose_mul_self_eq_zero_iff] at hz
    rw [hz, Matrix.mul_zero] at ha
    exact hne (sub_eq_zero.mp ha).symm
  have hh : 0 < (X - Y).trace.re :=
    lt_of_le_of_ne (posSemidef_trace_re_nonneg hp)
      (fun he => ht (Complex.ext he.symm (posSemidef_trace_im_zero hp)))
  rwa [trace_sub, Complex.sub_re, sub_pos] at hh

/-- The trace decreases precisely when the chosen common subspace misses
part of the support of this row. -/
theorem carry_short_trace_lt_iff (hx : X.PosSemidef) (hv : Vᴴ * V = 1) (hf : X * F = V) :
    ((Vᴴ * F)⁻¹).trace.re < X.trace.re ↔ V * Vᴴ * X ≠ X := by
  have hi : ∀ x, V *ᵥ x = 0 → x = 0 := by
    intro x hh
    have ht := congrArg (fun v => Vᴴ *ᵥ v) hh
    simpa only [mulVec_mulVec, hv, one_mulVec, mulVec_zero] using ht
  have ht (M : Matrix τ τ ℂ) : (V * M * Vᴴ).trace = M.trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hv, Matrix.one_mul]
  constructor
  · intro hsmall he
    have he' : X * (V * Vᴴ) = X := by
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hx.isHermitian.eq] using
        congrArg Matrix.conjTranspose he
    have hb : V * (Vᴴ * X * V) * Vᴴ = X := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.mul_assoc, he']
    have hc := (shorted_order_iff hx hf hi (M := Vᴴ * X * V)).mp hb.le
    have hle := loewnerLE_trace_re ((loewnerLE_iff_le _ _).mpr hc)
    rw [← ht, hb] at hle
    exact hsmall.not_ge hle
  · intro hne
    rw [← ht]
    apply carry_trace_strict (shorted_order_le hx hf hi)
    intro eq
    apply hne
    rw [← eq]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc V Vᴴ V, hv, Matrix.mul_one]

theorem carry_short_trace_lt_one (hx : IsQuantumState X) (hv : Vᴴ * V = 1) (hf : X * F = V)
    (hne : V * Vᴴ * X ≠ X) : ((Vᴴ * F)⁻¹).trace.re < 1 := by
  simpa only [hx.2, Complex.one_re] using (carry_short_trace_lt_iff hx.1 hv hf).mpr hne

end QuantumCommon
