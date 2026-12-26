import MixSequence
import MixTest
import TiltedRead

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 

open Real
theorem read_mix (W : Packet L) (i j : PhaseLabel L) (a b : ℝ)
    (p : 0 ≤ a) (q : 0 ≤ b) (u : a+b = 1) (δ : ℝ) (d : 0 < δ) :
    ∃ k : PhaseLabel L, freq k = a • freq i + b • freq j ∧
      exp (-δ) • (readOp k W)⁻¹ ≤ a • (readOp i W)⁻¹ + b • (readOp j W)⁻¹ :=
  mix_sequence W i j a b p q u (mix_test W i j a b p q u) δ d

theorem read_blend (W : Packet L) (i j : PhaseLabel L) (a b : ℝ)
    (p : 0 ≤ a) (q : 0 ≤ b) (u : a+b = 1) (δ : ℝ) (d : 0 < δ)
    (s t : ℝ) (v : 0 < s) (w : 0 < t) :
    ∃ k : PhaseLabel L, freq k = a • freq i + b • freq j ∧
      exp (a * log s + b * log t - δ) • (readOp k W)⁻¹ ≤
        (a*s) • (readOp i W)⁻¹ + (b*t) • (readOp j W)⁻¹ := by
  let f : L ⊕ L → L := Sum.elim id id
  let y : L ⊕ L → ℝ := Sum.elim (fun _ => log s) (fun _ => log t)
  obtain ⟨k,r,e⟩ := read_mix (tiltBack W f y) (pushLabel Sum.inl i) (pushLabel Sum.inr j)
    a b p q u δ d
  refine ⟨pushLabel f k,push_identity f k i j Sum.inl Sum.inr
    (fun _ => rfl) (fun _ => rfl) a b r,?_⟩
  have g : CircleLimits.slope (freq k) y = a * log s + b * log t := by
    rw [r,add_slope,pull_value,pull_value]
    simp only [y,Sum.elim_inl,Sum.elim_inr,flat_slope]
  have e' : exp (-δ) • (readOp k (tiltBack W f y))⁻¹ ≤
      a • (s • (readOp i W)⁻¹) + b • (t • (readOp j W)⁻¹) := by
    rw [← tilted_left W i s t v,← tilted_right W j s t w]
    exact e
  rw [tilted_read,g,smul_smul,smul_smul] at e'
  rw [sub_eq_add_neg,add_comm _ (-δ),exp_add,mul_smul]
  exact e'

end CircleRead
#print axioms CircleRead.read_mix
#print axioms CircleRead.read_blend
