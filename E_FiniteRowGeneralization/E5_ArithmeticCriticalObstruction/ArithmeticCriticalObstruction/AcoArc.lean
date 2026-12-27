import AcoMain
import PacketArcThreshold

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

open CongruentForms PacketSystems
open scoped ENNReal
variable {u v : ℝ}

theorem critical_arc (hu : 1 < u) (hv : 0 < v)
    (ht : Real.log v / Real.log u ∈ Set.Icc (1/3:ℝ) (2/3)) :
    ∃ X Y : PacketSystems.States Bool,
      Exact (src u v) X.val.val.val ∧ Exact X.val.val.val (src u v) ∧
      Exact (tgt u v) Y.val.val.val ∧ Exact Y.val.val.val (tgt u v) ∧
      arcInf X Y = 1 ∧ ∀ p : Probe Bool, p.eval Y ≤ p.eval X := by
  have a := experiment_faithful (zero_lt_one.trans hu) hv
  let X : PacketSystems.States Bool :=
    ⟨⟨packetOf (src u v) (fun i => (a false i).1), inferInstanceAs (Nonempty Site)⟩,
      fun i => (a false i).2⟩
  let Y : PacketSystems.States Bool :=
    ⟨⟨packetOf (tgt u v) (fun i => (a true i).1), inferInstanceAs (Nonempty Site)⟩,
      fun i => (a true i).2⟩
  have h : rate X Y = 1 := rate_one hu hv ht
  refine ⟨X,Y,exact_id _,exact_id _,exact_id _,exact_id _,(probe_rate X Y).symm.trans h,?_⟩
  intro p
  have t : ENNReal.ofReal 1 ≤ rate X Y := by rw [h,ENNReal.ofReal_one]
  simpa only [one_mul] using (probe_criterion zero_le_one).mp t p

end ArithmeticCriticalObstruction

