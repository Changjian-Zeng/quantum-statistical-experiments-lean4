import QuantumSpectral.Column
import QuantumSpectral.GramInverse
import QuantumSpectral.TraceSum
import QuantumSpectral.Pieces

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}


theorem simultaneous_order (X Y : Mat (Fin m)) (h : X+Y = 1) :
    ∃ T : Mat (Fin m), Eff T ∧ 1 - T ≤ X*Xᴴ + X*Xᴴ ∧ T ≤ Yᴴ*Y + Yᴴ*Y := by
  obtain ⟨M,hm,pm,cm⟩ := gram_inverse X Y h
  have e : Yᴴ + Xᴴ = 1 := by rw [add_comm, ← conjTranspose_add,h,conjTranspose_one]
  obtain ⟨N,hn,pn,cn⟩ := gram_inverse Yᴴ Xᴴ e
  rw [conjTranspose_conjTranspose,conjTranspose_conjTranspose] at hn
  have left : 1 - Yᴴ*N*Y = X*M*Xᴴ := (sub_eq_iff_eq_add).mpr (column_identity X Y M N h hm hn).symm
  refine ⟨Yᴴ*N*Y,⟨pn.conjTranspose_mul_mul_same _,by rw [left];exact pm.mul_mul_conjTranspose_same _⟩,?_,?_⟩
  · have k := cm.mul_mul_conjTranspose_same X
    rw [left,Matrix.le_iff]
    rwa [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul, Matrix.add_mul] at k
  · have k := cn.conjTranspose_mul_mul_same Y
    rw [Matrix.le_iff]
    rwa [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul, Matrix.add_mul] at k

theorem trace_mono {A B C : Mat (Fin m)} (ha : A.PosSemidef) (h : B ≤ C) :
    (A*B).trace.re ≤ (A*C).trace.re := by
  have t := trace_pair ha (Matrix.le_iff.mp h)
  rwa [Matrix.mul_sub,trace_sub,Complex.sub_re,sub_nonneg] at t

/-- One test for all labels, with separate guarantees on both errors. -/
theorem simultaneous (X Y : Mat (Fin m)) (h : X+Y = 1) :
    ∃ T : Mat (Fin m), Eff T ∧
      (∀ H : Mat (Fin m), H.PosSemidef → (H*(1-T)).trace.re ≤ 2 * (Xᴴ * H * X).trace.re) ∧
      (∀ G : Mat (Fin m), G.PosSemidef → (G*T).trace.re ≤ 2 * (Y * G * Yᴴ).trace.re) := by
  obtain ⟨T,ht,k,l⟩ := simultaneous_order X Y h
  refine ⟨T,ht,fun H hh => ?_,fun G hg => ?_⟩
  · have z := trace_mono hh k
    rwa [Matrix.mul_add,trace_add,Complex.add_re,← Matrix.mul_assoc,trace_mul_cycle,← two_mul] at z
  · have z := trace_mono hg l
    rwa [Matrix.mul_add,trace_add,Complex.add_re,← Matrix.mul_assoc,trace_mul_cycle,← two_mul] at z

theorem quadratic_cost {H G : Mat (Fin m)} (hh : H.PosSemidef) (hg : G.PosSemidef)
    (X Y : Mat (Fin m)) (h : X+Y = 1) :
    ∃ T : Mat (Fin m), Eff T ∧ risk H G T ≤
      2 * ((Xᴴ * H * X).trace.re + (Y * G * Yᴴ).trace.re) := by
  obtain ⟨T,ht,l,r⟩ := simultaneous X Y h
  exact ⟨T,ht,by rw [risk,mul_add];exact add_le_add (l H hh) (r G hg)⟩

end QuantumSpectral
