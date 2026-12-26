import InstrumentOrder

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid Real Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 900000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem weight_continuous (hn : ∀ i, 0 ≤ degreePart c i) :
    Continuous (weightFactor c) :=
  continuous_finsetProd _ fun i _ => (continuous_apply i).rpow_const (fun _ => Or.inr (hn i))

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {s : J → L → ℝ}

theorem instrument_closed (h : Ordinary c g) (X : Packet L) (Y : J → Packet L)
    (U : ∀ j, Matrix (Y j).D X.D ℂ) (hs : ∀ j i, 0 ≤ s j i)
    (hv : Covers g (∑ j, (U j)ᴴ * U j))
    (le : ∀ j i, U j * X.val i * (U j)ᴴ ≤ s j i • (Y j).val i) :
    symRadius c g X ≤ ∑ j, weightFactor c (s j) * symRadius c g (Y j) := by
  let f (u : ℝ) := ∑ j, weightFactor c (fun i => s j i + u) * symRadius c g (Y j)
  have cf : Continuous f := by
    apply continuous_finsetSum
    intro j _
    refine Continuous.mul ?_ continuous_const
    apply (weight_continuous (degree_parts h.nonneg h.degree).1).comp
    exact continuous_pi fun _ => continuous_const.add continuous_id
  have l : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := cf.continuousWithinAt
  have e : f 0 = ∑ j, weightFactor c (s j) * symRadius c g (Y j) := by simp [f]
  rw [e] at l
  apply ge_of_tendsto l
  filter_upwards [self_mem_nhdsWithin] with u hu
  have up : 0 < u := hu
  refine instrument_order (s := fun j i => s j i + u) h X Y U
    (fun j i => add_pos_of_nonneg_of_pos (hs j i) up) hv fun j i => (le j i).trans ?_
  exact smul_le_smul_of_nonneg_right (le_add_of_nonneg_right up.le)
    ((Y j).hp i).posSemidef.nonneg

end CongruentForms
#print axioms CongruentForms.weight_continuous
#print axioms CongruentForms.instrument_closed