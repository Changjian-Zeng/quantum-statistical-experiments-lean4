import ArcMargins
import TangentComparison

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon CongruentForms
open OrderFamily Filter Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1100000
variable {T : Type}
open scoped ENNReal
variable [Fintype T] [DecidableEq T] {X Y : States T} {R : ℝ}

variable [Nonempty T]

omit [DecidableEq T] in
theorem tangent_of_arcs (U V : States T) (h : lowerTables U.val.val V.val.val 1) :
    tangent_tests U V 1 := by
  intro i D r
  rw [one_mul]
  exact tangent_substate (Z := U) (Y := V) r (substate_output h)

theorem probe_criterion (hr : 0 ≤ R) :
    ENNReal.ofReal R ≤ rate X Y ↔ ∀ p : Probe T, R * p.eval Y ≤ p.eval X :=
  margin_of_probes tangent_of_arcs hr

theorem table_criterion (hr : 0 ≤ R) :
    ENNReal.ofReal R ≤ rate X Y ↔
      lowerTables X.val.val Y.val.val R ∧ ∀ i, upperTables i X.val.val Y.val.val R :=
  (probe_criterion hr).trans cutoff_iff

theorem probe_witness (hr : 0 ≤ R) :
    rate X Y < ENNReal.ofReal R ↔ ∃ p : Probe T, p.eval X < R * p.eval Y := by
  rw [← not_le,probe_criterion hr]
  push Not
  rfl

theorem probe_rate (X Y : States T) :
    rate X Y = ⨅ p : {s : Probe T // 0 < s.eval Y}, ENNReal.ofReal (p.val.eval X / p.val.eval Y) :=
  (identify_arcs tangent_of_arcs X Y).1

theorem probe_weak (X Y : States T) :
    cutoff X Y 1 ↔ AtLeastOne X.val.val.val Y.val.val.val :=
  (identify_arcs tangent_of_arcs X Y).2.1.trans (weak_criterion X Y).symm

theorem probe_strict (X Y : States T) :
    (∃ t : ℝ, 1 < t ∧ cutoff X Y t) ↔ StrictGain X.val.val.val Y.val.val.val :=
  (identify_arcs tangent_of_arcs X Y).2.2.trans (strong_criterion X Y).symm

end PacketSystems
