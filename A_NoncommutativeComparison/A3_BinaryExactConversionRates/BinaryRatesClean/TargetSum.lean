import TargetWeight
noncomputable section
namespace TargetForms
open NearForms CommonForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

open CircleLimits
variable {G : L → Sq D} {p t : L → ℝ}

omit [DecidableEq D] in
theorem sum_form (p t : L → ℝ) (G : L → Sq D) (n : ℕ) (j : (Fin n → D) → ℂ) :
    (star j ⬝ᵥ (weightedSum p t G n *ᵥ j)).re =
      ∑ i, tilted p t n i * component (G i) n j := by
  simp only [weightedSum, component, Matrix.sum_mulVec, smul_mulVec, dotProduct_sum,
    dotProduct_smul, Complex.re_sum, ← Complex.coe_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem target_pos (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (a : ∀ i, (G i).PosDef) (t : L → ℝ) (n : ℕ) : (weightedSum p t G n).PosDef := by
  classical
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, p i ≠ 0 by rw [hs]; exact one_ne_zero)
  let A i := tilted p t n i • tensorPowerMat (G i) n
  have pos : (A k).PosDef := (tensorPowerMat_posDef (a k) n).smul
    (mul_pos (lt_of_le_of_ne (hn k) (Ne.symm hk)) (exp_pos _))
  have ps : (∑ i ∈ Finset.univ.erase k, A i).PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    exact Finset.sum_nonneg fun i _ => smul_nonneg (mul_nonneg (hn i) (exp_pos _).le)
      (tensorPowerMat_posDef (a i) n).posSemidef.nonneg
  change (∑ i, A i).PosDef
  rw [← Finset.add_sum_erase _ A (Finset.mem_univ k)]
  exact pos.add_posSemidef ps

omit [Fintype L] in
theorem tilted_nn (hn : ∀ i, 0 ≤ p i) (t : L → ℝ) (n : ℕ) (i : L) :
    0 ≤ tilted p t n i := mul_nonneg (hn i) (exp_pos _).le
end TargetForms
#print axioms TargetForms.sum_form
#print axioms TargetForms.target_pos
#print axioms TargetForms.tilted_nn
