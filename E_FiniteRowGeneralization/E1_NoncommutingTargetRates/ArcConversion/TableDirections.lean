import TableBounds
import OrderFamily

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon OrderFamily Real
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 550000
variable {T : Type} {X Y : States T} {R : ℝ}

variable [Fintype T] {w : T → ℝ} {g : Packet T → ℝ}

theorem forward_direction (respect : Respects X Y) (hr : 0 ≤ R)
    (h : ∀ f : States T → ℝ, Stable X f → R * f Y ≤ f X)
    (r : OrderFamily.Reading w g) (d : OrderFamily.Forward g) :
    log (g X.val.val) ≤ R * log (g Y.val.val) := by
  have q := directional_bound respect hr h (g := fun A => -log (g A.val.val))
    (fun A B e => neg_le_neg (log_le_log (r.pos B.val.val B.val.property)
      (d B.val.val A.val.val e))) (fun A B => by
        change -log (g (A.val.val.prod B.val.val)) = _
        rw [r.mul,log_mul (r.pos _ A.val.property).ne' (r.pos _ B.val.property).ne']
        ring)
  linarith

theorem backward_direction (respect : Respects X Y) (hr : 0 ≤ R)
    (h : ∀ f : States T → ℝ, Stable X f → R * f Y ≤ f X)
    (r : OrderFamily.Reading w g) (d : OrderFamily.Backward g) :
    R * log (g Y.val.val) ≤ log (g X.val.val) := by
  refine directional_bound respect hr h (g := fun A => log (g A.val.val))
    (fun A B e => log_le_log (r.pos A.val.val A.val.property)
      (d B.val.val A.val.val e)) (fun A B => ?_)
  change log (g (A.val.val.prod B.val.val)) = _
  rw [r.mul,log_mul (r.pos _ A.val.property).ne' (r.pos _ B.val.property).ne']

theorem table_directions [DecidableEq T] (respect : Respects X Y) (hr : 0 ≤ R)
    (h : ∀ f : States T → ℝ, Stable X f → R * f Y ≤ f X) :
    OrderFamily.lowerTables X.val.val Y.val.val R ∧
      ∀ i, OrderFamily.upperTables i X.val.val Y.val.val R := by
  let : Nonempty X.val.val.D := X.val.property
  let : Nonempty Y.val.val.D := Y.val.property
  refine ⟨OrderFamily.lower_iff.mpr ?_,fun _ => OrderFamily.upper_iff.mpr ?_⟩
  · exact fun _ _ r _ _ => forward_direction respect hr h r.toReading r.mono
  exact fun _ _ r _ _ _ => backward_direction respect hr h r.toReading r.mono

end PacketSystems
