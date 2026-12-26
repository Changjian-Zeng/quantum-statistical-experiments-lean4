import QuantumCommon.SpinPlace
import QuantumCommon.EnergyMass
import QuantumCommon.SpinUnitary

/-! Block coordinates for the compressed two-level experiment. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

def spinRecord (p : ℝ) (n : ℕ) : Matrix (spinSpace n) (spinSpace n) ℂ :=
  diagonal fun x => (spinWeight p n x.1.val x.2.val : ℂ)

def spinTurn (c s : ℝ) (n : ℕ) : Matrix (spinSpace n) (spinSpace n) ℂ :=
  blockDiagonal' fun b : Fin (n/2+1) => spinMatrix c s (n-2*b.val)

theorem spin_turn_unit {c s : ℝ} (n : ℕ) (hu : c^2+s^2 = 1) :
    (spinTurn c s n)ᴴ * spinTurn c s n = 1 := by
  rw [spinTurn, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
  simp_rw [spin_unitary hu]
  exact blockDiagonal'_one

theorem spin_record_trace (p : ℝ) (n : ℕ) : (spinRecord p n).trace = 1 := by
  rw [spinRecord, trace_diagonal, Fintype.sum_sigma]
  simp only [← Complex.ofReal_sum]
  rw [Fin.sum_univ_eq_sum_range (fun b : ℕ => ∑ i : Fin (n-2*b+1), spinWeight p n b i),
    spin_mass, Complex.ofReal_one]

theorem spin_record_state {p : ℝ} (n : ℕ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    IsQuantumState (spinRecord p n) := by
  refine ⟨?_, spin_record_trace p n⟩
  apply Matrix.PosSemidef.diagonal
  intro x
  have hb : 2*x.1.val ≤ n := by omega
  exact Complex.nonneg_iff.mpr ⟨mul_nonneg (mul_nonneg (spin_mult_pos hb).le
    (pow_nonneg (sub_nonneg.mpr hq) _)) (pow_nonneg hp _), rfl⟩

theorem spin_turn_state {p c s : ℝ} (n : ℕ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (hu : c^2+s^2 = 1) :
    IsQuantumState (spinTurn c s n * spinRecord p n * (spinTurn c s n)ᴴ) := by
  refine ⟨(spin_record_state n hp hq).1.mul_mul_conjTranspose_same _, ?_⟩
  rw [trace_mul_comm, ← Matrix.mul_assoc, spin_turn_unit n hu, Matrix.one_mul, spin_record_trace]

end QuantumCommon
