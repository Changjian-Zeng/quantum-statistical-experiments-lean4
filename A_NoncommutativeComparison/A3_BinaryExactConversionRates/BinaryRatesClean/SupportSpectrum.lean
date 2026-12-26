import BridgeAudit

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {I D U : Type} [Fintype I] [Fintype D] [Fintype U]
    {Z : Sq I} {v : U → ℝ} {S : U → Sq I} {A : Matrix I D ℂ}

theorem support_complete [DecidableEq D] (ha : Aᴴ * A = 1) (he : A * Aᴴ = ∑ j, S j) :
    ∑ j, Aᴴ * S j * A = 1 := by
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← he, ← Matrix.mul_assoc, ha,
    Matrix.one_mul, ha]

theorem support_restore (h : AtSpectrum Z v S) (he : A * Aᴴ = ∑ j, S j) :
    A * (Aᴴ * Z * A) * Aᴴ = Z := by
  have r : Z * (∑ j, S j) = Z := by rw [Matrix.mul_sum]; simp only [h.eig, h.expand]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ A Aᴴ, he, h.support, r]

theorem support_state (h : AtSpectrum Z v S) (he : A * Aᴴ = ∑ j, S j)
    (hz : IsQuantumState Z) : IsQuantumState (Aᴴ * Z * A) := by
  refine ⟨hz.1.conjTranspose_mul_mul_same A, ?_⟩
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, he, h.support, hz.2]

theorem support_spectrum (h : AtSpectrum Z v S) (he : A * Aᴴ = ∑ j, S j) :
    AtSpectrum (Aᴴ * Z * A) v (fun j => Aᴴ * S j * A) := by
  have mul (i j : U) : Aᴴ * S i * A * (Aᴴ * S j * A) = Aᴴ * (S i * S j) * A := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ A Aᴴ,
      he, Matrix.mul_assoc (Aᴴ * S i), h.hit, Matrix.mul_assoc Aᴴ (S i) (S j)]
  refine ⟨h.pos,h.inj,?_,?_,?_,?_,?_⟩
  · intro j
    simp [Matrix.IsHermitian, (h.herm j).eq, Matrix.mul_assoc]
  · intro j
    rw [mul, h.idem]
  · intro j hz
    have r : S j * (∑ k, S k) = S j := by
      simpa only [conjTranspose_mul, h.sumH.eq, (h.herm _).eq] using
        congrArg Matrix.conjTranspose (h.hit j)
    apply h.ne j
    have hl : A * (Aᴴ * S j * A) * Aᴴ = S j := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ A Aᴴ, he, h.hit, r]
    rw [← hl, hz, Matrix.mul_zero, Matrix.zero_mul]
  · intro i j ne
    rw [mul, h.orth i j ne, Matrix.mul_zero, Matrix.zero_mul]
  · rw [← h.expand, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul]

end WordFixed

#print axioms WordFixed.support_complete
#print axioms WordFixed.support_restore
#print axioms WordFixed.support_state
#print axioms WordFixed.support_spectrum
