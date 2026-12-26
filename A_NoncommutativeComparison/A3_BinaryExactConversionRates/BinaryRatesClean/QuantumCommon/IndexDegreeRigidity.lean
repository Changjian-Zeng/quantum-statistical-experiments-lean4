import QuantumCommon.IndexDegreeQubit
import Mathlib.Tactic.LinearCombination

/-! Rigidity of simultaneous unitary conjugation for a noncommuting qubit pair. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
variable {A B Z : Sq (Fin 2)}

private def indexDegree_vector (A : Sq (Fin 2)) : Fin 3 → ℂ :=
  ![A 0 0 - A 1 1, A 0 1, A 1 0]

private theorem indexDegree_minors (A B : Sq (Fin 2)) :
    Commute A B ↔ ∀ i j, indexDegree_vector A i * indexDegree_vector B j =
      indexDegree_vector A j * indexDegree_vector B i := by
  constructor
  · intro h i j
    have he (u v : Fin 2) := congrArg (fun M : Sq (Fin 2) => M u v) h.eq
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at he
    fin_cases i <;> fin_cases j <;> simp [indexDegree_vector]
    · linear_combination he 0 1
    · linear_combination -he 1 0
    · linear_combination -he 0 1
    · linear_combination he 0 0
    · linear_combination he 1 0
    · linear_combination -he 0 0
  · intro h
    show A * B = B * A
    ext i j : 1
    have h01 := h 0 1
    have h02 := h 0 2
    have h12 := h 1 2
    simp [indexDegree_vector] at h01 h02 h12
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination h12
    · linear_combination h01
    · linear_combination -h02
    · linear_combination -h12

/-- The common commutant of a noncommuting pair of two by two matrices is scalar.
No positivity or Hermitian assumption is needed. -/
theorem indexDegree_qubit_scalar (hne : ¬ Commute A B) (ha : Commute A Z) (hb : Commute B Z) :
    ∃ c : ℂ, Z = c • (1 : Sq (Fin 2)) := by
  have hzero (k : Fin 3) : indexDegree_vector Z k = 0 := by
    by_contra hk
    apply hne
    rw [indexDegree_minors] at ha hb ⊢
    intro i j
    apply mul_right_cancel₀ hk
    calc
      _ = indexDegree_vector A i * (indexDegree_vector B k * indexDegree_vector Z j) := by
        rw [mul_assoc, hb j k]
      _ = indexDegree_vector B k * (indexDegree_vector A i * indexDegree_vector Z j) := by ring
      _ = indexDegree_vector B k * (indexDegree_vector A j * indexDegree_vector Z i) := by
        rw [ha i j]
      _ = indexDegree_vector A j * (indexDegree_vector B k * indexDegree_vector Z i) := by ring
      _ = _ := by rw [← hb i k, mul_assoc]
  have h0 := hzero 0
  have h1 := hzero 1
  have h2 := hzero 2
  simp [indexDegree_vector, sub_eq_zero] at h0 h1 h2
  refine ⟨Z 1 1,?_⟩
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [h0,h1,h2]

variable {U V : Sq (Fin 2)}

private theorem indexDegree_intertwine (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (he : U * A * Uᴴ = V * A * Vᴴ) : Commute A (Vᴴ * U) := by
  have h := congrArg (fun M : Sq (Fin 2) => Vᴴ * M * U) he
  simp only [← Matrix.mul_assoc, hv, Matrix.one_mul, Matrix.mul_assoc _ Uᴴ U,
    hu, Matrix.mul_one] at h
  exact (Matrix.mul_assoc A Vᴴ U).symm.trans h.symm

/-- Two simultaneous conjugating unitaries differ by one global phase. -/
theorem indexDegree_qubit_unique_phase (hne : ¬ Commute A B)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (ha : U * A * Uᴴ = V * A * Vᴴ) (hb : U * B * Uᴴ = V * B * Vᴴ) :
    ∃ c : ℂ, star c * c = 1 ∧ U = c • V := by
  obtain ⟨c,hc⟩ := indexDegree_qubit_scalar hne (indexDegree_intertwine hu hv ha)
    (indexDegree_intertwine hu hv hb)
  have hv' : V * Vᴴ = 1 := mul_eq_one_comm.mp hv
  have he : U = c • V := by
    rw [← Matrix.one_mul U, ← hv', Matrix.mul_assoc, hc, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨c,?_,he⟩
  rw [he, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hv, smul_smul] at hu
  simpa using congrArg (fun M : Sq (Fin 2) => M 0 0) hu

/-- The conjugation action itself is unique on all matrices. -/
theorem indexDegree_qubit_unique (hne : ¬ Commute A B)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (ha : U * A * Uᴴ = V * A * Vᴴ) (hb : U * B * Uᴴ = V * B * Vᴴ)
    (M : Sq (Fin 2)) : U * M * Uᴴ = V * M * Vᴴ := by
  obtain ⟨c,hc,he⟩ := indexDegree_qubit_unique_phase hne hu hv ha hb
  rw [he, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, hc, one_smul]

end QuantumCommon
