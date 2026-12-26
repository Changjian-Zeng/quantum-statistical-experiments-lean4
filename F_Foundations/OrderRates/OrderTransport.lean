import OrderRates
import QuantumCommon.KrausBridge
import QuantumCommon.KeptWord
import QuantumCommon.ParallelTensor
import QuantumCommon.KronMass
import QuantumCommon.BlockMass

noncomputable section
namespace OrderRates
open QuantumCommon CatalystCenterPetz

theorem two_domains {h a b : ℕ} (X : QuantumUnified.Experiment h a)
    (Y : QuantumUnified.Experiment h b) :
    (QuantumUnified.PTPConvertible X Y ↔ PositiveExact X Y) ∧
    (QuantumUnified.ExactConvertible X Y ↔ Exact X Y) ∧
    (QuantumUnified.ExactConvertible X Y → QuantumUnified.PTPConvertible X Y) :=
  ⟨unified_ptp_iff X Y, unified_exact_iff X Y, fun g =>
    (unified_ptp_iff X Y).mpr (exact_positive ((unified_exact_iff X Y).mp g))⟩

theorem word_rates {I A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (X : I → QCert.Sq A) (Y : I → QCert.Sq B) :
    asymptoticRateOf (fun n m => Exact (fun i => QCert.tpow (X i) n)
        (fun i => QCert.tpow (Y i) m)) = asymptoticRateOf (plainBlocks X Y) ∧
    asymptoticRateOf (fun n m => PositiveExact (fun i => QCert.tpow (X i) n)
        (fun i => QCert.tpow (Y i) m)) = asymptoticRateOf (positive X Y) := by
  constructor
  · exact congrArg asymptoticRateOf (funext fun n => funext fun m => propext (word_exact_iff X Y n m))
  · exact congrArg asymptoticRateOf (funext fun n => funext fun m => propext (word_positive_iff X Y n m))

end OrderRates
