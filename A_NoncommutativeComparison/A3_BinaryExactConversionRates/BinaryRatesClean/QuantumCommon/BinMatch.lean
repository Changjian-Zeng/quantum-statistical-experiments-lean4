import QuantumCommon.BinScreen

noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace QuantumCommon

open QCert
open scoped Kronecker
set_option maxHeartbeats 1200000

variable {I U : Type} [Fintype U] [DecidableEq U]

variable {V : Type} [Fintype V] [DecidableEq V]

theorem binMatch_diagonal (P : Matrix V U ℂ) (d : U → ℝ) (e : V → ℝ)
    (f : ℝ → ℝ) (h : realDiag e * P = P * realDiag d) :
    realDiag (fun i => f (e i)) * P = P * realDiag (fun i => f (d i)) := by
  ext i j
  have he := congrArg (fun Q : Matrix V U ℂ => Q i j) h
  simp only [realDiag, diagonal_mul, mul_diagonal] at he ⊢
  by_cases hz : P i j = 0
  · rw [hz,mul_zero,zero_mul]
  · rw [mul_comm (P i j)] at he
    have hd : e i = d j := Complex.ofReal_injective (mul_right_cancel₀ hz he)
    rw [hd,mul_comm]

theorem binMatch_interval (S : Sq U) (T : Matrix V U ℂ)
    (d : U → ℝ) (e : V → ℝ) (b : ℝ → ℕ)
    (hs : Sᴴ * S = 1) (ht : Tᴴ * T = 1)
    (h : realDiag e * (T * Sᴴ) = (T * Sᴴ) * realDiag d) :
    BinInterval (binEffects S) (binEffects T)
      (fun i => b (d i) + 1) (fun i => b (e i)) := by
  intro z _ _
  have a := binMatch_diagonal _ _ _ (fun y => binSum z (b y + 1)) h
  have q := congrArg (fun P : Matrix V U ℂ => Tᴴ * P * S) a
  simp only [Matrix.mul_assoc, hs, Matrix.mul_one] at q
  rw [← Matrix.mul_assoc Tᴴ T, ht, Matrix.one_mul] at q
  rw [binEffects_eval, binEffects_eval, Matrix.mul_assoc, Matrix.mul_assoc, q, sub_self]
  exact PosSemidef.zero

theorem binMatch_basis {A : Sq U} {R : Sq V} {L : Matrix V U ℂ}
    (ha : A.IsHermitian) (hr : R.IsHermitian)
    (h : R * L = (4:ℂ) • (L * A)) :
    let S := (ha.eigenvectorUnitary : Sq U)ᴴ
    let T := (hr.eigenvectorUnitary : Sq V)ᴴ * L
    realDiag hr.eigenvalues * (T * Sᴴ) =
      (T * Sᴴ) * realDiag (fun i => 4 * ha.eigenvalues i) := by
  let P : Sq U := ha.eigenvectorUnitary
  let Q : Sq V := hr.eigenvectorUnitary
  have ep : Pᴴ * P = 1 := Unitary.coe_star_mul_self _
  have eq : Qᴴ * Q = 1 := Unitary.coe_star_mul_self _
  have e : A * P = P * realDiag ha.eigenvalues := by
    calc
      A * P = (P * realDiag ha.eigenvalues * Pᴴ) * P :=
        congrArg (fun X => X * P) (spec_eq ha)
      _ = _ := by rw [Matrix.mul_assoc, ep, Matrix.mul_one]
  have f : Qᴴ * R = realDiag hr.eigenvalues * Qᴴ := by
    calc
      Qᴴ * R = Qᴴ * (Q * realDiag hr.eigenvalues * Qᴴ) :=
        congrArg (fun X => Qᴴ * X) (spec_eq hr)
      _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, eq, Matrix.one_mul]
  have g : realDiag (fun i => 4 * ha.eigenvalues i) =
      (4:ℂ) • realDiag ha.eigenvalues := by
    ext i j
    simp [realDiag, diagonal_apply, mul_ite]
  change _ * (Qᴴ * L * Pᴴᴴ) = (Qᴴ * L * Pᴴᴴ) * _
  rw [conjTranspose_conjTranspose, g, Matrix.mul_smul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ Qᴴ, ← f, Matrix.mul_assoc, ← Matrix.mul_assoc R L, h,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, e]

end QuantumCommon
