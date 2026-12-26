import RayPower
import TypeMaximum
import PhaseCover
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}

open ExteriorPowers

theorem lower_all [Nonempty X.D] (h : Ordinary c g) (e : Expanding g)
    (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (f : ∀ x : X.D → ℂ, (∑ i, ‖x i‖^2) = 1 → PowerBound c g X x n r) :
    1 ≤ ((n:ℝ)+1)^(2*Fintype.card X.D) * r := by
  have : Nonempty (symPacket X n).D := (type_nonempty X.D n).to_subtype
  obtain ⟨I,fi,di,y,w,hy,hw,hb,hc⟩ := phase_cover (D:=X.D) (n:=n) (type_maximum n)
  have b := Bound.total Finset.univ (fun i => Bound.scale h (hw i) (f (y i) (hy i)))
  have l := Bound.lower h e (b.weaken hc le_rfl)
  rw [ordinary_symmetric_top h X,← Finset.sum_mul,← mul_assoc] at l
  have p := pow_pos ((radius_pos_iff h X).mpr ‹_›) n
  exact (one_le_of_le_mul_right₀ p l).trans (mul_le_mul_of_nonneg_right hb hr)

end RayForms
#print axioms RayForms.lower_all
