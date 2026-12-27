import TablePowers

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon OrderFamily Real
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 550000
variable {T : Type} {X Y : States T} {R : ℝ}

variable [Fintype T] [DecidableEq T]

theorem peak_of_equal
    (e : ∀ (U V : States T) (b : T) (c : T → ℝ) (f : Packet T → ℝ),
      upperTables b U.val.val V.val.val 1 → Peak c f → c b = 1 → (∑ i, c i) = 0 →
        f V.val.val ≤ f U.val.val)
    (up : ∀ i, upperTables i X.val.val Y.val.val R) (hr : 0 ≤ R) :
    peak_tests X Y R := by
  intro b c F hb hs _ r
  refine direction_of_repeat (X := X) (Y := Y) (g := fun A => log (F A.val.val))
    (fun A B p => log_le_log (r.pos A.val.val A.val.property)
      (r.mono B.val.val A.val.val p)) (fun A B => ?_) hr ?_
  · change log (F (A.val.val.prod B.val.val)) = _
    rw [r.mul,log_mul (r.pos _ A.val.property).ne' (r.pos _ B.val.property).ne']
  intro n m _ hm
  exact log_le_log (r.pos _ (many Y m).val.property) (e _ _ b c F (upper_powers (up b) hm) r hb hs)

end PacketSystems
