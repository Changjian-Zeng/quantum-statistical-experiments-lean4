import QuantumSpectral.Basic
import Mathlib.Tactic.NoncommRing

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}


private theorem contraction {D : Mat (Fin m)} (hd : D.PosSemidef) :
    ∃ U : Mat (Fin m), U * (1+D) = 1 ∧ Eff U := by
  let C := 1+D
  have pc : C.PosDef := PosDef.one.add_posSemidef hd
  let U := C⁻¹
  have pu : U.PosSemidef := pc.inv.posSemidef
  have u : U*C = 1 := nonsing_inv_mul C ((isUnit_iff_isUnit_det C).mp pc.isUnit)
  have v : C*U = 1 := mul_eq_one_comm.mp u
  refine ⟨U,u,pu,?_⟩
  have h : (C*C-C).PosSemidef := by
    have k := Matrix.posSemidef_conjTranspose_mul_self D
    rw [show Dᴴ = D from hd.1] at k
    rw [show C*C-C = D+D*D by unfold C; noncomm_ring]
    exact hd.add k
  have z := h.conjTranspose_mul_mul_same U
  rwa [show Uᴴ = U from pu.1, Matrix.mul_sub, ← Matrix.mul_assoc, u, Matrix.one_mul,
    Matrix.sub_mul, v, Matrix.one_mul] at z

theorem gram_inverse (X Y : Mat (Fin m)) (e : X + Y = 1) :
    ∃ M : Mat (Fin m), M * (Xᴴ*X + Yᴴ*Y) = 1 ∧ M.PosSemidef ∧
      (1 + 1 - M).PosSemidef := by
  let G := Xᴴ*X + Yᴴ*Y
  have d : G + G = 1 + (X-Y)ᴴ * (X-Y) := by
    have t : (X+Y)ᴴ * (X+Y) = 1 := by simp [e]
    conv_rhs => lhs; rw [← t]
    rw [conjTranspose_add,conjTranspose_sub]
    unfold G
    noncomm_ring
  obtain ⟨U,hU,h⟩ := contraction (posSemidef_conjTranspose_mul_self (X-Y))
  refine ⟨U+U,?_,h.1.add h.1,?_⟩
  · change (U+U)*G = 1
    rw [Matrix.add_mul, ← Matrix.mul_add, d, hU]
  · rw [show (1:Mat (Fin m))+1-(U+U) = (1-U)+(1-U) by abel]
    exact h.2.add h.2

end QuantumSpectral
