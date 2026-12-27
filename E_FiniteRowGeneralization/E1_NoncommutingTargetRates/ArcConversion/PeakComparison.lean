import PeakCut
import CharacterOrdinary
noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid CongruentForms SingleSign RegularBridge ArcFamily ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000
open PacketSystems WindowBridge
variable {L : Type} [Fintype L] {S : System L → System L → Prop} {x y : System L} {a d : ℝ}

theorem spectral_beneath [Nonempty L] (P Q : Input L)
    (h : ∀ (w : L → ℝ) (g : Packet L → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      Lower w g → g P.val < g Q.val) :
    RowCompare.cancel lower (state P) (state Q) := by
  by_contra d
  obtain ⟨T,l,hT,bad,tot⟩ := RowCompare.compare_total (lower_law L) d
  have t : FullOrder T := ⟨l,hT,tot,_,_,bad⟩
  obtain ⟨w,u,e,r⟩ := Lift.lower_packet t.pos t.one t.add t.mul t.reverse
  have z := h w _ u e r
  rw [Lift.packet_value _ _ P.property,Lift.packet_value _ _ Q.property] at z
  exact z.not_ge (t.mono ((tot _ _).resolve_left bad))

theorem lower_beneath [Nonempty L] (P Q : Input L) (h : lowerTables P.val Q.val 1)
    (ha : 1 < a) :
    RowCompare.cancel lower (state P) (flat L (one_pos.trans ha) * state Q) := by
  have hp := P.property
  have hq := Q.property
  apply spectral_beneath P (PacketSystems.join (weight L a (one_pos.trans ha)) Q)
  intro w g u e r
  let _ : Nonempty P.val.D := hp
  let _ : Nonempty Q.val.D := hq
  have z := lower_comparison h r u e
  rw [one_mul] at z
  have ht := (Real.log_le_log_iff (r.pos _ hp) (r.pos _ hq)).mp z
  have eq : (weight L a (one_pos.trans ha)).val = scalarInput (fun _ => log a) := by
    unfold weight scalarInput packetOf
    simp [exp_log (one_pos.trans ha)]
  change _ < g ((weight L a _).val.prod Q.val)
  rw [r.mul,eq,r.scalar,← Finset.mul_sum,e,mul_one,exp_log (one_pos.trans ha)]
  exact ht.trans_lt (lt_mul_of_one_lt_left (r.pos _ hq) ha)

end OrderFamily
