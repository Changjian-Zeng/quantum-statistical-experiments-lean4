import QuantumCommon.Core

/-! Kraus families for reducing and restoring multiplicities. -/
noncomputable section
namespace QuantumCommon
open Matrix

variable {G Y I : Type} [Fintype G] [Fintype Y]
    (d : I → ℕ) (U : ∀ i, Matrix G (Fin (d i + 1)) ℂ)
    (C : ∀ i, Matrix Y (Fin (d i + 1)) ℂ) (m : I → ℝ)

def spinForward (i : I) : Matrix Y G ℂ := C i * (U i)ᴴ

def spinReverse (i : I) : Matrix G Y ℂ :=
  (Real.sqrt (m i) : ℂ)⁻¹ • (U i * (C i)ᴴ)

theorem spin_inverse_square {a : ℝ} (ha : 0 < a) :
    (Real.sqrt a : ℂ)⁻¹ * (Real.sqrt a : ℂ)⁻¹ = (a : ℂ)⁻¹ := by
  rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt ha.le]

variable [Fintype I] [DecidableEq G] [DecidableEq Y]

omit [Fintype G] [DecidableEq Y] in
theorem spin_forward_complete
    (hc : ∀ i, (C i)ᴴ * C i = 1) (hf : ∑ i, U i * (U i)ᴴ = 1) :
    ∑ i, (spinForward d U C i)ᴴ * spinForward d U C i = 1 := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hf
  rw [spinForward, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (C i)ᴴ, hc, Matrix.one_mul]

omit [Fintype Y] [DecidableEq G] in
theorem spin_reverse_complete
    (hu : ∀ i, (U i)ᴴ * U i = 1) (hm : ∀ i, 0 < m i)
    (hw : ∑ i, (m i : ℂ)⁻¹ • (C i * (C i)ᴴ) = 1) :
    ∑ i, (spinReverse d U C m i)ᴴ * spinReverse d U C m i = 1 := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hw
  rw [spinReverse, conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
    conjTranspose_mul, conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, spin_inverse_square (hm i), Matrix.mul_assoc, ← Matrix.mul_assoc (U i)ᴴ,
    hu, Matrix.one_mul]

end QuantumCommon

