import PairTraceBound
import SingleCompare

noncomputable section
namespace ArcOrder
open Matrix JointGrid QCert CongruentForms CircleRead PeakForms TargetForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {K : Type*} [Fintype K] {L : Type} [Fintype L]

theorem pair_compare (i : PhaseLabel (Pairs L)) (X Y : Packet L)
    (J : K → Matrix Y.D X.D ℂ) (e : ∑ k, (J k)ᴴ * J k = 1)
    (a : ∀ l k, J k * (X.val l ^ 2)⁻¹ * (J k)ᴴ ≤ (Y.val l ^ 2)⁻¹)
    {s : ℝ} (r : 0 < s) :
    traceValue (TargetForms.overlap (readOp i) (partner i)) s (plusInput X) ≤
      (Fintype.card X.D : ℝ) * ((Fintype.card K : ℝ) ^ 2) ^ s *
        traceValue (TargetForms.overlap (readOp i) (partner i)) s (plusInput Y) := by
  have h (k : K) (l : Option L) :
      J k * (show Sq X.D from extended (plusInput X) l) * (J k)ᴴ ≤
        (show Sq Y.D from extended (plusInput Y) l) := by
    cases l with
    | none => exact kraus_unit_push J e k
    | some l =>
      change J k * ((X.val l)ᴴ * X.val l)⁻¹ * (J k)ᴴ ≤ ((Y.val l)ᴴ * Y.val l)⁻¹
      rw [(X.hp l).isHermitian.eq, (Y.hp l).isHermitian.eq, ← sq, ← sq]
      exact a l k
  refine pair_trace_bound
    (read_pos i (sidePacket Prod.fst (plusInput X)))
    (read_pos (reflect i) (sidePacket Prod.snd (plusInput X)))
    (read_pos i (sidePacket Prod.fst (plusInput Y)))
    (read_pos (reflect i) (sidePacket Prod.snd (plusInput Y))) J e ?_ ?_ r
  · exact fun k => read_push i (sidePacket Prod.fst (plusInput X))
      (sidePacket Prod.fst (plusInput Y)) (J k) (fun j => h k j.1)
  · exact fun k => partner_push i (sidePacket Prod.snd (plusInput X))
      (sidePacket Prod.snd (plusInput Y)) (J k) (fun j => h k j.2)

omit [Fintype L] in
theorem pair_empty (i : PhaseLabel (Pairs L)) (X Y : Packet L) [IsEmpty X.D]
    (s d : ℝ) :
    traceValue (TargetForms.overlap (readOp i) (partner i)) s (plusInput X) =
      (Fintype.card X.D : ℝ) * d *
        traceValue (TargetForms.overlap (readOp i) (partner i)) s (plusInput Y) := by
  let _ : IsEmpty (plusInput X).D := ‹IsEmpty X.D›
  rw [trace_empty, Fintype.card_eq_zero, Nat.cast_zero, zero_mul, zero_mul]

end ArcOrder
#print axioms ArcOrder.pair_compare
#print axioms ArcOrder.pair_empty
