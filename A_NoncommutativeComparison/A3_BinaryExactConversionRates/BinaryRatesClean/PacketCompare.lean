import PairCompare

noncomputable section
namespace ArcOrder
open Matrix JointGrid QCert CongruentForms CircleRead PeakForms TargetForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

theorem packet_compare {K : Type*} [Fintype K] {L : Type} [Fintype L]
    (i : PhaseLabel (Pairs L)) (X Y : Packet L) (J : K → Matrix Y.D X.D ℂ)
    (e : ∑ k, (J k)ᴴ * J k = 1) (a : ∀ l k, J k * X.val l * (J k)ᴴ ≤ Y.val l)
    {s : ℝ} (r : 0 < s) :
    traceValue (TargetForms.overlap (readOp i) (partner i)) s X ≤
      (Fintype.card X.D : ℝ) * ((Fintype.card K : ℝ) ^ 2) ^ s *
        traceValue (TargetForms.overlap (readOp i) (partner i)) s Y := by
  have h (k : K) (l : Option L) : J k * extended X l * (J k)ᴴ ≤ extended Y l := by
    cases l with
    | none => exact kraus_unit_push J e k
    | some l => exact a l k
  refine pair_trace_bound (read_pos i (sidePacket Prod.fst X))
    (read_pos (reflect i) (sidePacket Prod.snd X)) (read_pos i (sidePacket Prod.fst Y))
    (read_pos (reflect i) (sidePacket Prod.snd Y)) J e ?_ ?_ r
  · exact fun k => read_push i (sidePacket Prod.fst X) (sidePacket Prod.fst Y) (J k)
      (fun j => h k j.1)
  · exact fun k => partner_push i (sidePacket Prod.snd X) (sidePacket Prod.snd Y) (J k)
      (fun j => h k j.2)

end ArcOrder
#print axioms ArcOrder.packet_compare
