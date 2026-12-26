import AxisPeak
import MatrixMix
import PeakSelection
import EntryControl
import InfQuadratic
import TiltInterval

noncomputable section
namespace CircleLimits
open Matrix Real QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L D E : Type} {I : Type*} {p : I → L → ℝ} {h : I → ℝ} {w : L → ℝ}
variable {a b r t : ℝ}

variable {X Y : Packet L} {c : L → ℝ} {g : Packet L → ℝ}
variable {N M : I → ∀ W : Packet L, Sq W.D}

open MeasureTheory
variable [Fintype L]

structure CircleData (c : L → ℝ) (p : I → L → ℝ)
    (N M : I → ∀ W : Packet L, Sq W.D) : Prop where
  left : ∀ i, Compatible (N i)
  right : ∀ i, Compatible (M i)
  cj : ∀ i X, N i (conjInput X) = (M i X).map star
  iv : ∀ i X, N i (invInput X) = (M i X)⁻¹
  nn : ∀ i l, 0 ≤ p i l
  total : ∀ i, ∑ l, p i l = 1
  has : ∃ i, p i = degreePart c
  atom : Monochrome p N
  upper : ∀ i W, N i W ≤ ∑ l, p i l • W.val l
  lower : ∀ i W, (N i W)⁻¹ ≤ ∑ l, p i l • (W.val l)⁻¹
  scale : ∀ i, p i = degreePart c → ∀ (W : Packet L) (t : L → ℝ) (h : ∀ l, 0 < t l),
    N i (stretchBy t h W) = weightFactor c t • N i W
  blend : ∀ (W : Packet L) (i j : I) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
    ∀ ε : ℝ, 0 < ε → ∀ s t : ℝ, 0 < s → 0 < t →
      ∃ k, p k = a • p i + b • p j ∧ exp (a * log s + b * log t - ε) • (N k W)⁻¹ ≤
        (a * s) • (N i W)⁻¹ + (b * t) • (N j W)⁻¹
  adjust : ∀ W, ∃ C : ℝ, ∀ i, ∃ j, p j = degreePart c ∧
    N i W ≤ exp (C * dist (p i) (degreePart c)) • N j W

def SphereInput (p : I → L → ℝ) (N : I → ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ (W : Packet L), Nonempty W.D → ∃ μ : Measure (W.D → ℂ),
    IsProbabilityMeasure μ ∧ AngularLaw μ ∧
      ∀ (y : L → ℝ) (x : W.D → ℂ), star x ⬝ᵥ x = 1 →
        ∀ m, 0 < m → Variation μ (envelope p N W y) x m

theorem envelope_continuous (d : CircleData c p N M) (W : Packet L)
    [Nonempty W.D] (y : L → ℝ) : Continuous (envelope p N W y) := by
  have : Nonempty I := d.has.nonempty
  let A := fun i => exp (slope (p i) y) • (N i W)⁻¹
  obtain ⟨K,v,b⟩ := tilt_interval d.nn d.total d.lower W y
  have t (i) := (((d.left i).pos W).inv.smul (exp_pos (slope (p i) y))).posSemidef
  have e : envelope p N W y = (fun z => sInf (Set.range (fun i => quad (A i) z))) := by
    funext z
    simp only [envelope,A,quad,smul_mulVec,dotProduct_smul,← Complex.coe_smul,
      smul_eq_mul,Complex.re_ofReal_mul,inverseForm]
  rw [e]
  exact inf_quadratic v (fun i => entry_control (t i) (b i))

end CircleLimits
#print axioms CircleLimits.CircleData
#print axioms CircleLimits.SphereInput
#print axioms CircleLimits.envelope_continuous
