import PTP
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace QCert

theorem common_sq {I : Type} [Fintype I] [DecidableEq I] {Q : Sq I}
    (hq : Q.PosSemidef) (h : (1 - Q).PosSemidef) : Q ^ 2 ≤ Q := by
  let U := CFC.sqrt Q
  have hu : Uᴴ = U := (CFC.sqrt_nonneg Q).posSemidef.1
  have huu : U * U = Q := CFC.sqrt_mul_sqrt_self Q hq.nonneg
  have hmul : U * Q * U = Q ^ 2 := by
    calc
      _ = U * (U * U) * U := by rw [huu]
      _ = (U * U) * (U * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [huu, sq]
  have hcon := h.mul_mul_conjTranspose_same U
  rw [hu, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, huu, hmul] at hcon
  exact hcon

theorem common_bound {I : Type} [Fintype I] [DecidableEq I] {A B C Z : Sq I}
    (ha : A.PosDef) (hc : C.PosSemidef) (he : C * A⁻¹ * C = B)
    (hz : Z.PosSemidef) (hza : (A - Z).PosSemidef) (hzb : (B - Z).PosSemidef) :
    (C - Z).PosSemidef := by
  let U := CFC.sqrt A⁻¹
  have hu : Uᴴ = U := (CFC.sqrt_nonneg A⁻¹).posSemidef.1
  have huu : U * U = A⁻¹ := CFC.sqrt_mul_sqrt_self _ ha.posSemidef.inv.nonneg
  have hv : A * U * U = 1 := by
    rw [Matrix.mul_assoc, huu, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp ha.isUnit)]
  have hau : U * A * U = 1 := by rw [Matrix.mul_assoc]; exact mul_eq_one_comm.mp hv
  have hq : (U * Z * U).PosSemidef := by
    simpa only [hu] using hz.mul_mul_conjTranspose_same U
  have hd : (U * C * U).PosSemidef := by
    simpa only [hu] using hc.mul_mul_conjTranspose_same U
  have hqa := hza.mul_mul_conjTranspose_same U
  rw [hu, Matrix.mul_sub, Matrix.sub_mul, hau] at hqa
  have hqb := hzb.mul_mul_conjTranspose_same U
  rw [hu, Matrix.mul_sub, Matrix.sub_mul] at hqb
  have hsq : (U * C * U) ^ 2 = U * B * U := by
    rw [← he, ← huu, sq]
    simp only [Matrix.mul_assoc]
  have hle : U * Z * U ≤ (U * C * U) ^ 2 := by rw [hsq]; exact hqb
  have hroot := CFC.monotone_sqrt ((common_sq hq hqa).trans hle)
  rw [CFC.sqrt_sq _ hq.nonneg, CFC.sqrt_sq _ hd.nonneg, Matrix.le_iff,
    ← Matrix.sub_mul, ← Matrix.mul_sub] at hroot
  have hv' : U * (A * U)ᴴ = 1 := by
    simpa only [conjTranspose_mul, hu, conjTranspose_one] using congrArg Matrix.conjTranspose hv
  have hres := hroot.mul_mul_conjTranspose_same (A * U)
  rw [← Matrix.mul_assoc (A * U), ← Matrix.mul_assoc (A * U), hv, Matrix.one_mul,
    Matrix.mul_assoc, hv', Matrix.mul_one] at hres
  exact hres

theorem common_trace {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {R S L : Sq I} {A B C : Sq J} {T : Sq I →ₗ[ℂ] Sq J}
    (ht : PTP T) (hr : T R = A) (hs : T S = B)
    (ha : A.PosDef) (hc : C.PosSemidef) (he : C * A⁻¹ * C = B)
    (hl : L.PosSemidef) (hlr : (R - L).PosSemidef) (hls : (S - L).PosSemidef) :
    L.trace.re ≤ C.trace.re := by
  have hza := ht.1 _ hlr
  have hzb := ht.1 _ hls
  rw [map_sub, hr] at hza
  rw [map_sub, hs] at hzb
  have h := (common_bound ha hc he (ht.1 _ hl) hza hzb).trace_nonneg
  rw [trace_sub, ht.2] at h
  exact (sub_nonneg.mp h).1

end QCert
#print axioms QCert.common_sq
#print axioms QCert.common_bound
#print axioms QCert.common_trace
