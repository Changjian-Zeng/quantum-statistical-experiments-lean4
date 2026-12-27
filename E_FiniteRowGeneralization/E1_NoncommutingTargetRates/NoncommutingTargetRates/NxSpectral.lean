import NxFrame

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

variable {m : ℕ} {D I O R : Type} [Fintype D] [Fintype I] [Fintype O] [Fintype R]
    [DecidableEq D] [DecidableEq I] [DecidableEq O] [DecidableEq R]


theorem spectral_projection {P : Sq D} (hp : P.IsHermitian) (hi : P * P = P) (hn : P ≠ 0) :
    ∃ (V : Sq D) (w : D → ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      Vᴴ * P * V = diagonal w ∧ (∀ i, w i = 1 ∨ w i = 0) ∧ ∃ i, w i = 1 := by
  let V : Sq D := hp.eigenvectorUnitary.val
  let w := fun i => (hp.eigenvalues i : ℂ)
  have hc : Vᴴ * V = 1 := hp.eigenvectorUnitary.property.1
  have hr : V * Vᴴ = 1 := hp.eigenvectorUnitary.property.2
  have he : P = V * diagonal w * Vᴴ := hp.spectral_theorem
  have hx : Vᴴ * P * V = diagonal w := by
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hc,Matrix.one_mul,Matrix.mul_assoc,hc,
      Matrix.mul_one]
  have hw : ∀ i, w i = 1 ∨ w i = 0 := by
    have hd : diagonal w * diagonal w = diagonal w := by
      rw [← hx,Matrix.mul_assoc,← Matrix.mul_assoc V,← Matrix.mul_assoc V,
        hr,Matrix.one_mul,Matrix.mul_assoc,← Matrix.mul_assoc P,hi,Matrix.mul_assoc]
    rw [diagonal_mul_diagonal] at hd
    intro i
    have ho : w i * w i = w i := congrFun (diagonal_injective hd) i
    exact (mul_eq_zero.mp (show (w i-1)*w i = 0 by rw [sub_mul,ho,one_mul,sub_self])).imp
      sub_eq_zero.mp id
  refine ⟨V,w,hc,hr,hx,hw,?_⟩
  by_contra! hz
  have h : w = 0 := funext fun i => (hw i).resolve_left (hz i)
  apply hn
  simpa [h] using he

end NoncommutingTargetRates
