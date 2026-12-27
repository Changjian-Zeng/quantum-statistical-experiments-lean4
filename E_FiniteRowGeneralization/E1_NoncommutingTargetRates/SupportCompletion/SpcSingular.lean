import SpcRows

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {B : Type} [Fintype B] [DecidableEq B]

theorem singular_pair (U V : Sq B) :
    ∃ (L R : Sq B) (d : B → ℂ),
      Lᴴ * R = Uᴴ * V ∧ L * Lᴴ = diagonal d ∧ R * Rᴴ = 1 ∧
      (∀ Z : Sq B, U * Z = 0 → L * Z = 0) ∧
      ∀ (Z : Sq B) (j : B), V * Z = 0 → star (L.row j) ≠ 0 → R.row j ᵥ* Z = 0 := by
  let A := Uᴴ * V
  let h := isHermitian_conjTranspose_mul_self A
  let Q : Sq B := h.eigenvectorUnitary
  let d : B → ℂ := RCLike.ofReal ∘ h.eigenvalues
  have he : Aᴴ * A = Q * diagonal d * Qᴴ := h.spectral_theorem
  have hq : Qᴴ * Q = 1 := h.eigenvectorUnitary.2.1
  have hq' : Q * Qᴴ = 1 := h.eigenvectorUnitary.2.2
  let L := Qᴴ * Aᴴ
  have hl : L * A = diagonal d * Qᴴ := by
    unfold L
    rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,← Matrix.mul_assoc,hq,Matrix.one_mul]
  have hn : L * Lᴴ = diagonal d := by
    have hh : Lᴴ = A * Q := by simp [L]
    rw [hh,← Matrix.mul_assoc,hl,Matrix.mul_assoc,hq,Matrix.mul_one]
  refine ⟨L,Qᴴ,d,?_,hn,by rw [conjTranspose_conjTranspose,hq],?_,?_⟩
  · simp only [L,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,hq',Matrix.mul_one]
    rfl
  · intro Z hz
    simp only [L,A,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,hz,Matrix.mul_zero]
  intro Z j hz hj
  have hd : d j ≠ 0 := by
    have hp := dotProduct_star_self_pos_iff.mpr hj
    rw [star_star] at hp
    have hc : L.row j ⬝ᵥ star (L.row j) = d j := by
      simpa only [Matrix.mul_apply,conjTranspose_apply,diagonal_apply_eq,Matrix.row,dotProduct,
        Pi.star_apply] using congrArg (fun X : Sq B => X j j) hn
    exact hc ▸ hp.ne'
  have hk : diagonal d * (Qᴴ * Z) = 0 := by
    rw [← Matrix.mul_assoc,← hl,Matrix.mul_assoc]
    simp [A,Matrix.mul_assoc,hz]
  funext i
  have hh := congrArg (fun X : Sq B => X j i) hk
  simp only [diagonal_mul,Matrix.zero_apply] at hh
  exact (mul_eq_zero.mp hh).resolve_left hd

end SupportCompletion
