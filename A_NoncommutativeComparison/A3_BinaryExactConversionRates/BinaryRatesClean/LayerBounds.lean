import LayerLower
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

theorem packet_interval (X : Packet L) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
      (∀ i, x • (1:Sq X.D) ≤ X.val i) ∧ ∀ i, X.val i ≤ y • (1:Sq X.D) := by
  let r (i : L) := ((X.val i)⁻¹ * (1:Sq X.D)).trace.re
  let s (i : L) := ((1:Sq X.D)⁻¹ * X.val i).trace.re
  have l (i : L) := trace_dominate (Matrix.PosSemidef.one) (X.hp i)
  have u (i : L) := trace_dominate (X.hp i).posSemidef Matrix.PosDef.one
  have a : 0 ≤ ∑ i, r i := Finset.sum_nonneg fun i _ => (l i).1
  have b : 0 ≤ ∑ i, s i := Finset.sum_nonneg fun i _ => (u i).1
  have t : 0 < 1 + ∑ i, r i := by linarith
  refine ⟨_,_,inv_pos.mpr t,show 0 < 1+∑ i,s i by linarith,fun i => ?_,fun i => ?_⟩
  · have e : r i ≤ 1 + ∑ i, r i :=
      (Finset.single_le_sum (f:=r) (fun j _ => (l j).1) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    have v := (l i).2.trans (smul_le_smul_of_nonneg_right e (X.hp i).posSemidef.nonneg)
    have w := smul_le_smul_of_nonneg_left v (inv_pos.mpr t).le
    rwa [inv_smul_smul₀ t.ne'] at w
  · have e : s i ≤ 1 + ∑ i, s i :=
      (Finset.single_le_sum (f:=s) (fun j _ => (u j).1) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    exact (u i).2.trans (smul_le_smul_of_nonneg_right e zero_le_one)

def LocalRays (c : L → ℝ) (X Y : Packet L) (z K θ : ℝ) (n : ℕ) : Prop :=
  ∀ u : X.D → ℂ, (∑ i, ‖u i‖^2) = 1 →
    ∃ (U : Matrix (Fin n → Y.D) ↥(typeSet X.D n) ℂ) (s : L → ℝ),
      Uᴴ * U ≤ 1 ∧ (∀ i, 0 ≤ s i) ∧
      (∀ i, U * symAct (X.val i) n * Uᴴ ≤ s i • tensorPowerMat (Y.val i) n) ∧
      weightFactor c s < exp (n*z) ∧
      exp (-K*θ*n) < ∑ k, ‖(U *ᵥ pureCoord n u) k‖^2

end RayForms
#print axioms RayForms.packet_interval
#print axioms RayForms.LocalRays
