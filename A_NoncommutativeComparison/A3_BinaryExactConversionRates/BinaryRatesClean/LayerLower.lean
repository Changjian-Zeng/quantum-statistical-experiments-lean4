import SignedLayer
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

open ExteriorPowers

theorem layers_from_near (h : Ordinary c g) (q : NearSequence c g) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ X Y : Packet L, Nonempty X.D → Nonempty Y.D →
      FixedLayers c X Y (symRadius c g X / symRadius c g Y) θ := by
  obtain ⟨d,hd,p⟩ := universal_signed h q
  have dh := zero_lt_one.trans_le hd
  refine ⟨d⁻¹,inv_pos.mpr dh,inv_le_one_of_one_le₀ hd,?_⟩
  intro A B na nb n hn J fj nj v pos
  have : Nonempty (symPacket A n).D := (type_nonempty A.D n).to_subtype
  let u (i : J) : Branch (symPacket A n) := ⟨B.tensor n,v.U i,v.s i,v.nn i,v.order i⟩
  have y := pow_pos ((radius_pos_iff h B).mpr nb) n
  have val (i : J) : (u i).val c g = weightFactor c (v.s i) * symRadius c g B ^ n :=
    congrArg (fun a => weightFactor c (v.s i) * a) (radius_tensor h B n)
  have pe := p _ J u v.σ v.b v.sign v.total
    (fun i => (mul_pos (pos i) y).trans_eq (val i).symm) v.positive v.bound
  rw [ordinary_symmetric_top h A, signedSum] at pe
  simp only [val,mul_rpow (pos _).le y.le,← mul_assoc,← Finset.sum_mul] at pe
  rw [div_pow,div_rpow (pow_nonneg (sym_nonneg h A) _) y.le,
    div_le_iff₀ (rpow_pos_of_pos y _)]
  exact pe

end RayForms
#print axioms RayForms.layers_from_near
