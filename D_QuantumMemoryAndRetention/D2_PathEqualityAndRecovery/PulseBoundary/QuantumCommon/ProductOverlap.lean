import QuantumCommon.CommonCompare
import QuantumCommon.TensorCongruence

/-! One finite pair of classical laws works at every block length.
The comparison does not require an operational measurement. -/
noncomputable section
namespace QuantumCommon
open scoped ComplexOrder
open Matrix QCert
variable {I : Type} [Fintype I] [DecidableEq I] {A B V : Sq I} {d : I → ℝ}

def maximalMass (A B : Sq I) (n : ℕ) : ℝ :=
  sSup (commonTraces (tpow A n) (tpow B n))

theorem product_overlap_compare (ha : A.PosDef) (hb : B.PosDef)
    (hv : IsUnit V) (hd : ∀ i, 0 < d i)
    (ea : A = V * Vᴴ) (eb : B = V * diagonal (fun i => (d i : ℂ)) * Vᴴ) (n : ℕ) :
    overlap (colMass V) d n ≤ maximalMass A B n ∧
    maximalMass A B n ≤ 2 * overlap (colMass V) d n := by
  obtain ⟨v,hdn,hx,hy,hw⟩ := tensor_congruence hv hd ea eb n
  have hw' : colMass (tpow V n) = wordWeight (colMass V) n := funext hw
  have h := common_compare (tpow_pd ha n) (tpow_pd hb n) v hdn hx hy
  rw [hw'] at h
  exact h

end QuantumCommon
