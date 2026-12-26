import Tensor
import Common

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Matrix
open scoped ComplexOrder
namespace QCert

/-- A common input lower bound and a positive solution of the output
    mean equation bound every exact single-map conversion of tensor powers. -/
theorem common_tpow_trace {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {R S L : Sq I} {A B C : Sq J} {n m : ℕ}
    {T : Sq (IxPow I n) →ₗ[ℂ] Sq (IxPow J m)}
    (ht : PTP T) (hr : T (tpow R n) = tpow A m) (hs : T (tpow S n) = tpow B m)
    (ha : A.PosDef) (hc : C.PosSemidef) (he : C * A⁻¹ * C = B)
    (hl : L.PosSemidef) (hlr : (R - L).PosSemidef) (hls : (S - L).PosSemidef) :
    L.trace.re ^ n ≤ C.trace.re ^ m := by
  have h := common_trace ht hr hs (tpow_pd ha m) (tpow_psd hc m) (tpow_mean ha he m)
    (tpow_psd hl n) (tpow_mono hl hlr n) (tpow_mono hl hls n)
  rwa [tpow_trace_re hl, tpow_trace_re hc] at h

end QCert
#print axioms QCert.common_tpow_trace
