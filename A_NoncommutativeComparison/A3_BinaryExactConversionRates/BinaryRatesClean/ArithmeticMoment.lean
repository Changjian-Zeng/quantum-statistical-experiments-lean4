import ScalarRescale
import TiltEstimate

noncomputable section
namespace CircleLimits
open Matrix QCert QuantumCommon BlockDiagMemory JointGrid CongruentForms PeakForms
open scoped MatrixOrder ComplexOrder

theorem arithmetic_moment {L : Type} [Fintype L] {c : L → ℝ}
    {N : ∀ W : Packet L, Sq W.D} (hn : ∀ i, 0 ≤ c i) (hd : 0 < ∑ i, c i)
    (n : Compatible N)
    (scale : ∀ (W : Packet L) (t : L → ℝ) (h : ∀ i, 0 < t i),
      N (stretchBy t h W) = weightFactor c t • N W)
    (le : ∀ W, N W ≤ ∑ i, degreePart c i • W.val i)
    (W : Packet L) (m : ℕ) (j : (Fin m → W.D) → ℂ) :
    component (N W) m j ≤ weightFactor c (fun l => component (W.val l) m j) := by
  apply geometric_of_scale hn hd (fun i => component_nn (W.hp i) m j)
  intro t ht
  have e := le (stretchBy t ht (W.tensor m))
  rw [scale, n.tensor] at e
  change weightFactor c t • tensorPowerMat (N W) m ≤
    ∑ i, degreePart c i • (t i • tensorPowerMat (W.val i) m) at e
  have q := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp e).dotProduct_mulVec_nonneg j)).1
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] at q
  simpa only [component, Matrix.sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
    Complex.re_sum, ← Complex.coe_smul, smul_eq_mul, Complex.re_ofReal_mul] using q

end CircleLimits

#print axioms CircleLimits.arithmetic_moment
