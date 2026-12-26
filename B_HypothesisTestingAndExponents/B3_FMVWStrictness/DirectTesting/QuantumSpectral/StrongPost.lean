import QuantumSpectral.StrongSquare
import QuantumSpectral.StrongSym
import QuantumSpectral.TestOrder

namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

private theorem product_square_pair {d : ℕ} (B C : Space d) :
    sq (B*C) = expectation (C*Cᴴ) (Bᴴ*B) := by
  rw [sq, expectation, conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc Cᴴ Bᴴ B, Matrix.trace_mul_cycle]

/-- A bound on tensor powers controls every symmetric positive pairing. -/
theorem post_pair {m n : ℕ} {A D : Space (m^n)}
    (ha : A.PosSemidef) (sa : A ∈ symSubalg m n)
    (hd : D.PosSemidef) (sd : D ∈ symSubalg m n)
    (h : ∀ Z : Space m, sq Z ≤ 1 → expectation (matTensorPow (Z*Zᴴ) n) A ≤ 1) :
    expectation D A ≤ overhead m n * D.trace.re := by
  obtain ⟨B,hB,eB,eB'⟩ := sym_factor ha sa
  obtain ⟨C,hC,eC,eC'⟩ := sym_factor hd sd
  have tr : sq C = D.trace.re := by rw [sq, eC]
  have hx := (isUnitalStarSubalg_symSubalg m n).mul_mem hB hC
  have bound (Z : Space m) (hz : sq Z ≤ 1) :
      ‖evalWord n (B*C) Z‖ ≤ Real.sqrt D.trace.re := by
    have u : sq (Bᴴ * matTensorPow Z n) ≤ 1 := by
      rw [product_square_pair, conjTranspose_conjTranspose, eB', word_adj, ← word_mul]
      exact h Z hz
    rw [evalWord, conjTranspose_mul, Matrix.mul_assoc, ← tr]
    exact (sq_cauchy C _).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (by simpa using Real.sqrt_le_sqrt u))
  have p := symmetric_bound (B*C) hx bound
  rw [product_square_pair, eC', eB, Real.sq_sqrt (Complex.nonneg_iff.mp hd.trace_nonneg).1] at p
  exact p

/-- Permutation averaging extends the bound to arbitrary positive probes. -/
theorem post_effect {m n : ℕ} {A : Space (m^n)}
    (ha : A.PosSemidef) (sa : A ∈ symSubalg m n)
    (h : ∀ Z : Space m, sq Z ≤ 1 → expectation (matTensorPow (Z*Zᴴ) n) A ≤ 1) :
    Eff ((overhead m n)⁻¹ • A) := by
  have pos : 0 < overhead m n := by unfold overhead; positivity
  have hs := ha.smul (inv_pos.mpr pos).le
  refine ⟨hs, Matrix.le_iff.mp ((test_order hs PosSemidef.one).mpr ?_)⟩
  intro X hX
  obtain ⟨D,hd,sd,tr,law⟩ := sym_positive (m := m) (n := n) hX
  have b := post_pair ha sa hd sd h
  rw [expectation, law A sa, tr] at b
  unfold expectation
  rw [Matrix.one_mul, Matrix.smul_mul, trace_smul,
    Complex.smul_re, smul_eq_mul, Matrix.trace_mul_comm A X]
  exact (inv_mul_le_iff₀ pos).mpr b

end QuantumSpectral
