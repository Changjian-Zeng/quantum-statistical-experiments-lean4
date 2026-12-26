import QuantumCommon.MeanBlockCompress
import QuantumCommon.SignedTest

/-! A test on the original algebra can be evaluated entirely on the
support, with exactly the same error against an embedded reconstruction. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1100000

variable {I J τ : Type} [Fintype I] [Fintype J] {X E : Sq I} {A : τ → Sq I}

omit [Fintype J] in
theorem mean_compress_effect [DecidableEq I] [DecidableEq J]
    (V : Matrix I J ℂ) (hv : Vᴴ * V = 1) (he : BinaryEffect E) :
    BinaryEffect (Vᴴ * E * V) := by
  refine ⟨he.1.conjTranspose_mul_mul_same V,?_⟩
  have h := he.2.conjTranspose_mul_mul_same V
  rwa [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hv] at h

theorem mean_embed_trace (V : Matrix I J ℂ) (Z : Sq J) (E : Sq I) :
    (V*Z*Vᴴ*E).trace = (Z*(Vᴴ*E*V)).trace := by
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm V]
  simp only [Matrix.mul_assoc]

theorem mean_compress_test (V : Matrix I J ℂ)
    (hx : X.IsHermitian) (hs : V*Vᴴ*X=X) (E : Sq I) :
    (Vᴴ*X*V*(Vᴴ*E*V)).trace = (X*E).trace := by
  have h := congrArg Matrix.conjTranspose hs
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hx.eq] at h
  rw [← mean_embed_trace,← Matrix.mul_assoc,← Matrix.mul_assoc,hs,Matrix.mul_assoc X V Vᴴ,h]

theorem mean_compress_residual (V : Matrix I J ℂ)
    (hx : X.IsHermitian) (hs : V*Vᴴ*X=X) (E : Sq I) (Z : Sq J) :
    ((X-V*Z*Vᴴ)*E).trace = ((Vᴴ*X*V-Z)*(Vᴴ*E*V)).trace := by
  rw [Matrix.sub_mul,Matrix.sub_mul,trace_sub,trace_sub,mean_compress_test V hx hs,
    mean_embed_trace]

theorem mean_compress_trace (V : Matrix I J ℂ) (hs : V*Vᴴ*X=X) :
    (Vᴴ*X*V).trace = X.trace := by
  rw [trace_mul_cycle,hs]

theorem mean_compress_sum_trace [Fintype τ]
    (V : Matrix I J ℂ) (h : ∀ i, V*Vᴴ*A i=A i) :
    (∑ i, Vᴴ*A i*V).trace = (∑ i, A i).trace := by
  rw [trace_sum,trace_sum]
  exact Finset.sum_congr rfl (fun i _ => mean_compress_trace V (h i))

end QuantumCommon