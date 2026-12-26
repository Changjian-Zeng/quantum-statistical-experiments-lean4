import QuantumSpectral.Reading

/-! Binary testing against an arbitrary common pair of Gram witnesses. -/
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {ρ σ X Y P : Space m}

private theorem gram_pairing (B X : Space m) :
    sq (B * X) = (Bᴴ * B * (X * Xᴴ)).trace.re := by
  rw [sq, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Xᴴ Bᴴ B,
    Matrix.trace_mul_cycle, Matrix.trace_mul_comm]

/-- Weighted Cauchy with a possibly subnormalized second amplitude. -/
theorem metric_cauchy (hx : X * Xᴴ = ρ) (hy : Y * Yᴴ ≤ σ) (hp : P.PosSemidef) :
    ‖(Xᴴ * P * Y).trace‖ ≤ Real.sqrt (P * ρ).trace.re * Real.sqrt (P * σ).trace.re := by
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  rw [Matrix.star_eq_conjTranspose] at hb
  have t := sq_cauchy (B * X) (B * Y)
  rw [gram_pairing, gram_pairing, conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc Xᴴ Bᴴ B, ← hb, hx] at t
  exact t.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (trace_mono hp hy))
    (Real.sqrt_nonneg _))

/-- The residual gives an explicit equality obstruction for the binary experiment. -/
theorem binary_metric_identity {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp' : 0 ≤ 1-p) (hq' : 0 ≤ 1-q) :
    (p-q)^2 + (Real.sqrt p * Real.sqrt q + Real.sqrt (1-p) * Real.sqrt (1-q))^2 +
    (Real.sqrt p * Real.sqrt (1-p) - Real.sqrt q * Real.sqrt (1-q))^2 = 1 := by
  rw [add_sq (Real.sqrt p * _), sub_sq (Real.sqrt p * _)]
  simp only [mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sq_sqrt hp', Real.sq_sqrt hq']
  ring

theorem metric_gap (hr : ρ ∈ flatStates m) (hs : σ ∈ flatStates m)
    (hx : X * Xᴴ = ρ) (hy : Y * Yᴴ ≤ σ) (hp : P.PosSemidef) (hc : (1-P).PosSemidef) :
    (P * (ρ-σ)).trace.re ^ 2 + ‖(Xᴴ * Y).trace‖ ^ 2 ≤ 1 := by
  have a := metric_cauchy hx hy hp
  have b := metric_cauchy hx hy hc
  have n := trace_pair hc hr.1
  have k := trace_pair hc hs.1
  simp only [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re,
    hr.2, hs.2, Complex.one_re] at n k
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul, trace_sub, trace_sub,
    Complex.sub_re, Complex.sub_re, hr.2, hs.2, Complex.one_re] at b
  have split : (Xᴴ * Y).trace = (Xᴴ * P * Y).trace + (Xᴴ * (1-P) * Y).trace := by
    rw [← trace_add, ← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  have h := (norm_add_le _ _).trans (add_le_add a b)
  rw [← split] at h
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
  exact (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) h 2)).trans
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
      (binary_metric_identity (trace_pair hp hr.1) (trace_pair hp hs.1) n k))

end QuantumSpectral

#print axioms QuantumSpectral.metric_cauchy
#print axioms QuantumSpectral.binary_metric_identity
#print axioms QuantumSpectral.metric_gap
