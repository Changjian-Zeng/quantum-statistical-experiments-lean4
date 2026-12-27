import Small
import BlockDiagMemory.Basic

/-! Trace distance across the two orthogonal sectors of a completed state. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

variable {J : Type} [Fintype J] [DecidableEq J] {A B R Q U V E : Sq J}

theorem outer_absolute_witness (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ∃ F : Sq J, F.PosSemidef ∧ F * F = (A - B) * (A - B) ∧
      F.trace.re / 2 = traceDist A B ha hb := by
  let h := ha.sub hb
  let W : Sq J := h.eigenvectorUnitary
  let d := h.eigenvalues
  let p := fun j => |d j|
  have u : Wᴴ * W = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hp : (realDiag p).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨abs_nonneg _,rfl⟩
  refine ⟨W * realDiag p * Wᴴ, hp.mul_mul_conjTranspose_same W, ?_, ?_⟩
  · have he : A - B = W * realDiag d * Wᴴ := spec_eq h
    have rot (x : J → ℝ) :
        (W * realDiag x * Wᴴ) * (W * realDiag x * Wᴴ) =
          W * realDiag (fun i => x i ^ 2) * Wᴴ := by
      rw [show realDiag (fun i => x i ^ 2) = realDiag x * realDiag x by
        simp only [realDiag, diagonal_mul_diagonal, Complex.ofReal_mul, sq]]
      simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ Wᴴ W, u, Matrix.mul_one]
    rw [he,rot,rot]
    simp only [p,sq_abs]
  · rw [small_re_trace u]
    rfl

theorem outer_distance_square (ha : A.IsHermitian) (hb : B.IsHermitian)
    (he : E.PosSemidef) (eq : E * E = (A - B) * (A - B)) :
    traceDist A B ha hb = E.trace.re / 2 := by
  obtain ⟨F,hf,e,t⟩ := outer_absolute_witness ha hb
  have sqeq : F ^ 2 = E ^ 2 := by rw [sq, sq, eq, e]
  have h : F = E := by
    calc
      F = CFC.sqrt (F ^ 2) := (CFC.sqrt_sq F hf.nonneg).symm
      _ = E := by rw [sqeq,CFC.sqrt_sq E he.nonneg]
  exact h ▸ t.symm

theorem outer_anchor_annihilate (hq : Q.IsHermitian) (hr : R.PosSemidef)
    (hz : Q * R * Q = 0) : R * Q = 0 := by
  obtain ⟨T,hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hr.nonneg
  rw [Matrix.star_eq_conjTranspose] at hT
  have e : T * Q = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul,hq.eq,← Matrix.mul_assoc, Matrix.mul_assoc Q Tᴴ T,← hT,hz]
  rw [hT,Matrix.mul_assoc,e,Matrix.mul_zero]

omit [DecidableEq J] in
theorem outer_orthogonal_square (a : ℝ) (hr : R.IsHermitian) (he : E.IsHermitian)
    (hz : R * E = 0) :
    (a • R + E) * (a • R + E) = (a ^ 2) • (R * R) + E * E := by
  have k := congrArg Matrix.conjTranspose hz
  rw [conjTranspose_mul,hr.eq,he.eq,conjTranspose_zero] at k
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,hz,k,smul_zero,
    add_zero,zero_add,smul_smul,sq]

theorem outer_complete_distance (hq : Q.IsHermitian) (hq' : Q * Q = Q)
    (hr : IsQuantumState R) (hz : Q * R * Q = 0)
    (ha : A.PosSemidef) (ha' : Q * A * Q = A)
    (hb : B.PosSemidef) (hb' : Q * B * Q = B)
    (hu : IsQuantumState U) (hv : IsQuantumState V)
    (eu : U = (1 - A.trace.re) • R + A) (ev : V = (1 - B.trace.re) • R + B) :
    traceDist U V hu.1.1 hv.1.1 = traceDist A B ha.1 hb.1 +
      |A.trace.re - B.trace.re| / 2 := by
  have rk := outer_anchor_annihilate hq hr.1 hz
  have support : Q * (A - B) = A - B := by
    have f : Q * (A - B) * Q = A - B := by rw [Matrix.mul_sub, Matrix.sub_mul, ha', hb']
    calc
      _ = Q * (Q * (A - B) * Q) := congrArg (Q * ·) f.symm
      _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hq', f]
  have hz' : R * (A - B) = 0 := by
    rw [← support,← Matrix.mul_assoc,rk,Matrix.zero_mul]
  obtain ⟨F,hf,ef,tr⟩ := outer_absolute_witness ha.1 hb.1
  have rf : R * F = 0 := by
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    rw [conjTranspose_mul,hf.1.eq,hr.1.1.eq,← Matrix.mul_assoc, Matrix.mul_assoc R F F,
      ef,← Matrix.mul_assoc,hz',Matrix.zero_mul,Matrix.zero_mul,trace_zero]
  let a := B.trace.re - A.trace.re
  have u : U - V = a • R + (A - B) := by
    rw [eu,ev,add_sub_add_comm,← sub_smul]
    have sub : 1 - A.trace.re - (1 - B.trace.re) = a := by unfold a; ring
    rw [sub]
  have hp := (hr.1.smul (abs_nonneg a)).add hf
  have sqeq : (|a| • R + F) * (|a| • R + F) = (U - V) * (U - V) := by
    rw [u,outer_orthogonal_square _ hr.1.1 hf.1 rf, sq_abs, ef,
      outer_orthogonal_square _ hr.1.1 (ha.1.sub hb.1) hz']
  rw [outer_distance_square hu.1.1 hv.1.1 hp sqeq,trace_add,trace_smul,hr.2,
    Complex.add_re,Complex.smul_re,Complex.one_re,smul_eq_mul,mul_one,← tr,
    abs_sub_comm A.trace.re B.trace.re]
  unfold a
  ring

end QuantumCommon
