import NcLayerSupport
import NcDecode

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]

scoped notation "SliceCP" => (fun {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (V : Matrix J K ℂ) (F : CPTPMap I J) =>
    (CPMap.mk (CPMap.krausLen (CPTPMap.toCPMap F)) (fun r => (Matrix.conjTranspose V) * CPMap.kraus (CPTPMap.toCPMap F) r) : CPMap I K))

theorem slice_apply (V : Matrix J K ℂ) (F : CPTPMap I J) (A : Sq I) :
    (SliceCP V F).apply A = Vᴴ * F.apply A * V := by
  simp only [CPTPMap.apply,CPMap.apply,Matrix.mul_sum,Matrix.sum_mul,
    conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem slice_channel (V : Matrix J K ℂ) (F : CPTPMap I J)
    (hs : ∀ A, V * Vᴴ * F.apply A = F.apply A) :
    QCert.channel (SliceCP V F).toLinearMap := by
  have ht (A : Sq I) : ((SliceCP V F).krausSum * A).trace = ((1:Sq I)*A).trace := by
    rw [← CPMap.apply_trace,slice_apply,trace_mul_cycle,hs,F.apply_trace,Matrix.one_mul]
  have he : (SliceCP V F).krausSum = 1 := by
    ext i j
    specialize ht (single j i 1)
    simpa only [trace_mul_single,MulOpposite.op_one,one_smul] using ht
  exact kraus_channel (CPTPMap.mk (SliceCP V F) he)

theorem slice_back (V : Matrix J K ℂ) (F : CPTPMap I J)
    (hs : ∀ A, V * Vᴴ * F.apply A = F.apply A) (A : Sq I) :
    V * (SliceCP V F).apply A * Vᴴ = F.apply A := by
  have ha := congrArg Matrix.conjTranspose (hs Aᴴ)
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    CPTPMap.apply_conjTranspose,conjTranspose_conjTranspose] at ha
  rw [slice_apply,← Matrix.mul_assoc,← Matrix.mul_assoc,hs,Matrix.mul_assoc,ha]

end NoncommutingTargetRates
