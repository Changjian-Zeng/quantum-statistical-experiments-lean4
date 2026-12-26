import QuantumCommon.EnergyMass

/-! Quantum states obtained by summing isometric images of blocks. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {G : Type}

def spinBlock (p : ℝ) (n b : ℕ) (U : Matrix G (Fin (n-2*b+1)) ℂ) : Matrix G G ℂ :=
  U * diagonal (fun i : Fin (n-2*b+1) => (spinWeight p n b i : ℂ)) * Uᴴ

theorem spin_block_psd (p : ℝ) (n b : ℕ) (U : Matrix G (Fin (n-2*b+1)) ℂ)
    (hp : 0 ≤ p) (hq : p ≤ 1) (hb : 2*b ≤ n) :
    (spinBlock p n b U).PosSemidef := by
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  exact Complex.nonneg_iff.mpr ⟨mul_nonneg (mul_nonneg (spin_mult_pos hb).le
    (pow_nonneg (sub_nonneg.mpr hq) _)) (pow_nonneg hp _), rfl⟩

variable [Fintype G]

theorem spin_block_trace (p : ℝ) (n b : ℕ) (U : Matrix G (Fin (n-2*b+1)) ℂ)
    (hu : Uᴴ * U = 1) :
    (spinBlock p n b U).trace = ((∑ i : Fin (n-2*b+1), spinWeight p n b i : ℝ) : ℂ) := by
  rw [spinBlock, trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul, trace_diagonal,
    Complex.ofReal_sum]

theorem spin_block_total (p : ℝ) (n : ℕ) (U : ∀ b : ℕ, Matrix G (Fin (n-2*b+1)) ℂ)
    (hu : ∀ b ∈ Finset.range (n/2+1), (U b)ᴴ * U b = 1) :
    (∑ b ∈ Finset.range (n/2+1), spinBlock p n b (U b)).trace = 1 := by
  rw [trace_sum]
  exact (Finset.sum_congr rfl (fun b hb => spin_block_trace p n b (U b) (hu b hb))).trans
    (by rw [← Complex.ofReal_sum, spin_mass, Complex.ofReal_one])

theorem spin_block_state (p : ℝ) (n : ℕ) (U : ∀ b : ℕ, Matrix G (Fin (n-2*b+1)) ℂ)
    (hp : 0 ≤ p) (hq : p ≤ 1) (hu : ∀ b ∈ Finset.range (n/2+1), (U b)ᴴ * U b = 1) :
    IsQuantumState (∑ b ∈ Finset.range (n/2+1), spinBlock p n b (U b)) := by
  refine ⟨?_, spin_block_total p n U hu⟩
  apply Matrix.posSemidef_sum
  intro b hb
  rw [Finset.mem_range] at hb
  exact spin_block_psd p n b (U b) hp hq (by omega)

theorem spin_block_fin_state (p : ℝ) (n : ℕ)
    (U : ∀ b : Fin (n/2+1), Matrix G (Fin (n-2*b.val+1)) ℂ)
    (hp : 0 ≤ p) (hq : p ≤ 1) (hu : ∀ b, (U b)ᴴ * U b = 1) :
    IsQuantumState (∑ b, spinBlock p n b.val (U b)) := by
  constructor
  · apply Matrix.posSemidef_sum
    intro b _
    exact spin_block_psd p n b.val (U b) hp hq (by omega)
  · rw [trace_sum]
    refine (Finset.sum_congr rfl (fun b _ => spin_block_trace p n b.val (U b) (hu b))).trans ?_
    rw [← Complex.ofReal_sum,
      Fin.sum_univ_eq_sum_range (fun b : ℕ => ∑ i : Fin (n-2*b+1), spinWeight p n b i),
      spin_mass, Complex.ofReal_one]

end QuantumCommon
