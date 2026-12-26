import TiltedMoment
import SphereCompare
import EnvelopeEdge
import EnvelopePositive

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

theorem unit_space [Fintype D] {x : D → ℂ} (u : star x ⬝ᵥ x = 1) : Nonempty D := by
  by_contra! h
  simp [dotProduct] at u

theorem sphere_section (n : ∀ i, Compatible (N i)) (ne : Nonempty I)
    (nn : ∀ i l, 0 ≤ p i l) (tot : ∀ i, ∑ l, p i l = 1)
    (ar : ∀ i (W : Packet L), N i W ≤ ∑ l, p i l • W.val l)
    (b : Monochrome p N) (W : Packet L) (x : W.D → ℂ) (u : star x ⬝ᵥ x = 1)
    {μ : Measure (W.D → ℂ)} (s : SphereLaw μ)
    (peak : ∀ y, lengthPeak μ (envelope p N W y) x) :
    PeakSection W.val x p (sectionValue N W x) := by
  intro y k l
  have : Nonempty W.D := unit_space u
  let A := fun i => exp (y i) • (W.val i)⁻¹
  have pa (i) : (A i).PosDef := (W.hp i).inv.smul (exp_pos _)
  obtain ⟨K,t,den⟩ := direction_box pa
  refine ⟨K,t,?_⟩
  intro m hm
  obtain ⟨j,sym,jx,gi,ge⟩ := peak y m hm
  refine ⟨j,jx,?_⟩
  intro i
  have : Nonempty (symPacket W m).D := sym_inhabited W m
  have dp : 0 < sizeAt W.D m :=
    Nat.cast_pos.mpr (@Fintype.card_pos (symPacket W m).D _ this)
  have qp := envelope_positive n ne nn tot ar W y
  have ub := envelope_lower n ne W y x u l
  have r := ge.trans (inv_anti₀ (pow_pos (exp_pos k) m) (pow_le_pow_left₀ (exp_pos k).le ub m))
  obtain ⟨fi,eq⟩ := tilted_moment s (W.hp i) (y i) hm sym
  have ee := sphere_compare (A := A i) (m := m) (j := j) s t qp
    (fun z => envelope_upper n b W y z i) (den i)
  refine (integral_tilt dp t fi gi ee eq r).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sym_dim W m) t.le)
    (pow_nonneg (exp_pos _).le _)

end CircleLimits
#print axioms CircleLimits.unit_space
#print axioms CircleLimits.sphere_section
