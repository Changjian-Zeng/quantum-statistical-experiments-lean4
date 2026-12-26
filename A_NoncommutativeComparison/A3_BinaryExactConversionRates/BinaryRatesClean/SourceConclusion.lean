import StaticGrid
import AtomWitness
noncomputable section
namespace NearForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

variable {a θ : ℝ}

theorem dual_of_power (ha : 0 < a) (p : PowerWitness c X Y θ ((a^θ : ℝ) : ℂ)) :
    DualLayers c X Y a θ := by
  obtain ⟨f,e,t⟩ := p
  intro n hn
  obtain ⟨F,q,b⟩ := t n hn
  refine ⟨F,?_,b⟩
  have u := q 1
  rw [symAct_one,e,← Complex.ofReal_pow,← Real.rpow_mul_natCast ha.le,
    mul_comm θ,Real.rpow_natCast_mul ha.le] at u
  exact u

theorem power_threshold (h : Ordinary c g) [Nonempty X.D] [Nonempty Y.D]
    {z : ℝ} (hz : exp z < symRadius c g X / symRadius c g Y)
    (p : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → DualLayers c X Y (exp z) θ →
      ∃ s : ℂ, (exp z)^θ ≤ ‖s‖ ∧ PowerWitness c X Y θ s) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∃ s : ℂ, (exp z)^θ ≤ ‖s‖ ∧ VectorWitness c X Y θ s := by
  obtain ⟨θ,ht,hu,w⟩ := dual_threshold h X Y hz
  obtain ⟨s,l,v⟩ := p θ ht hu w
  have ne : s ≠ 0 := norm_pos_iff.mp ((rpow_pos_of_pos (exp_pos z) θ).trans_le l)
  exact ⟨θ,ht,hu,s,l,(power_iff_vector ne).mp v⟩

variable {I : Type*} {M : I → ∀ W : Packet L, Sq W.D}

theorem dual_reading_of_vectors
    (peak : ∀ X Y : Packet L, Nonempty X.D → Nonempty Y.D → ∀ z θ : ℝ, 0 < θ → θ ≤ 1 →
      DualLayers c X Y (exp z) θ → ∃ s : ℂ, (exp z)^θ ≤ ‖s‖ ∧ PowerWitness c X Y θ s)
    (read : ∀ X Y : Packet L, Nonempty X.D → Nonempty Y.D → ∀ z θ : ℝ, 0 < θ → θ ≤ 1 →
      ∀ s : ℂ, (exp z)^θ ≤ ‖s‖ → VectorWitness c X Y θ s → ∀ t : ℝ, t < z →
        ∃ i, exp t * topValue (M i) 1 Y ≤ topValue (M i) 1 X) : DualReading c M := by
  intro X Y hx hy z θ ht hu q
  obtain ⟨s,l,v⟩ := peak X Y hx hy z θ ht hu q
  have ne : s ≠ 0 := norm_pos_iff.mp ((rpow_pos_of_pos (exp_pos z) θ).trans_le l)
  exact read X Y hx hy z θ ht hu s l ((power_iff_vector ne).mp v)

end NearForms
#print axioms NearForms.dual_of_power
#print axioms NearForms.power_threshold
#print axioms NearForms.dual_reading_of_vectors
