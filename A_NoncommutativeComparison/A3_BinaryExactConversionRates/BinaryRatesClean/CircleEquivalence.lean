import SphereClosure
import HarmonicBound
import ScalarStretch
import WeightWitness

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

variable [Fintype L]

structure CircleLaw (c : L → ℝ) (p : I → L → ℝ)
    (N M : I → ∀ W : Packet L, Sq W.D) : Prop where
  left : ∀ i, Compatible (N i)
  right : ∀ i, Compatible (M i)
  cj : ∀ i X, N i (conjInput X) = (M i X).map star
  iv : ∀ i X, N i (invInput X) = (M i X)⁻¹
  nn : ∀ i l, 0 ≤ p i l
  total : ∀ i, ∑ l, p i l = 1
  atom : Monochrome p N
  upper : ∀ i W, N i W ≤ ∑ l, p i l • W.val l
  scalar : ∀ i, p i = degreePart c → ∀ y,
    N i (scalarInput y) = exp (slope (degreePart c) y) • (1 : Sq Unit)
  blend : ∀ (W : Packet L) (i j : I) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
    ∀ ε : ℝ, 0 < ε → ∀ s t : ℝ, 0 < s → 0 < t →
      ∃ k, p k = a • p i + b • p j ∧ exp (a * log s + b * log t - ε) • (N k W)⁻¹ ≤
        (a * s) • (N i W)⁻¹ + (b * t) • (N j W)⁻¹
  adjust : ∀ W, ∃ C : ℝ, ∀ i, ∃ j, p j = degreePart c ∧
    N i W ≤ exp (C * dist (p i) (degreePart c)) • N j W

theorem CircleLaw.data (d : CircleLaw c p N M) (hd : 0 < ∑ l, c l) : CircleData c p N M where
  left := d.left
  right := d.right
  cj := d.cj
  iv := d.iv
  nn := d.nn
  total := d.total
  has := weight_witness hd d.atom d.adjust
  atom := d.atom
  upper := d.upper
  lower i := harmonic_of_reverse (d.left i) (d.right i) (d.cj i) (d.iv i) (d.upper i)
  scale i e := scale_of_scalar (d.left i) (d.scalar i e)
  blend := d.blend
  adjust := d.adjust

theorem CircleData.fixed (d : CircleData c p N M) (i : I) (e : p i = degreePart c) :
    UpperLaw c (N i) := by
  refine ⟨d.scale i e,?_⟩
  intro W
  rw [← e]
  exact d.upper i W

theorem ray_iff_level (r : Ordinary c g) (d : CircleLaw c p N M)
    (s : SphereInput p N) :
    RayTest c g ↔ LevelTest c g (fun i : {i // p i = degreePart c} => M i.val) := by
  have k := d.data r.degree
  have f (i : {i // p i = degreePart c}) := d.right i.val
  have b := ray_iff_pure r (section_of_sphere k s) d.right
    (fun i => reflects_of_product (d.left i) (d.cj i) (d.iv i)) k.fixed
  have u := peak_iff_pure (N := fun i : {i // p i = degreePart c} => N i.val) r f
    (fun i => k.fixed i.val i.property) (fun i => d.cj i.val) (fun i => d.iv i.val)
  exact b.trans (u.symm.trans (peak_iff_level r f))

theorem ray_iff_finite (r : Ordinary c g) (d : CircleLaw c p N M)
    (s : SphereInput p N) :
    RayTest c g ↔ FiniteTest c g (fun i : {i // p i = degreePart c} => M i.val) :=
  (ray_iff_level r d s).trans (level_iff_finite r (fun i => d.right i.val))

end CircleLimits
#print axioms CircleLimits.CircleLaw
#print axioms CircleLimits.CircleLaw.data
#print axioms CircleLimits.CircleData.fixed
#print axioms CircleLimits.ray_iff_level
#print axioms CircleLimits.ray_iff_finite
