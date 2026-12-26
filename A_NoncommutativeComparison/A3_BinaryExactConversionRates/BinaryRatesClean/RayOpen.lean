import RayPower
import PureLength
import RayContact
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}


def RayTest (c : L → ℝ) (g : Packet L → ℝ) (X : Packet L) (x : X.D → ℂ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ u : Branch (symPacket X m),
    symRadius c g X ^ m * (∑ i, ‖(u.U *ᵥ pureCoord m x) i‖^2) ≤ u.val c g

theorem failure_open [Nonempty X.D] (h : Ordinary c g)
    (x : {z : X.D → ℂ | (∑ i, ‖z i‖^2) = 1}) (bad : ¬ RayTest c g X x.val) :
    ∃ (U : Set {z : X.D → ℂ | (∑ i, ‖z i‖^2) = 1}) (m : ℕ) (r : ℝ),
      IsOpen U ∧ x ∈ U ∧ 0 < m ∧ 0 ≤ r ∧ r < 1 ∧ ∀ y ∈ U, PowerBound c g X y.val m r := by
  unfold RayTest at bad
  push Not at bad
  obtain ⟨m,hm,u,fail⟩ := bad
  let R := symRadius c g X ^ m
  have pos : 0 < R := pow_pos ((radius_pos_iff h X).mpr ‹_›) m
  let q := u.val c g / R
  have hq : 0 ≤ q := div_nonneg (u.nn_val h) pos.le
  have lt : q < ∑ i, ‖(u.U *ᵥ pureCoord m x.val) i‖^2 := (div_lt_iff₀' pos).mpr fail
  obtain ⟨p,l,v⟩ := exists_between lt
  obtain ⟨a,b,ha,hb,ab,w⟩ := ray_contact u.U hq l
  let T := fun z : X.D → ℂ => ∑ i, ‖(u.U *ᵥ pureCoord m z) i‖^2
  have ct : Continuous T := continuous_test u.U
  refine ⟨{y | p < T y.val},m,a+b*q,isOpen_lt continuous_const (ct.comp continuous_subtype_val),
    v,hm,add_nonneg ha (mul_nonneg hb hq),ab,?_⟩
  intro y hy
  have up := w (pureCoord m y.val) (pure_length _ y.property _) (le_of_lt hy)
  have v₁ := Bound.scale h ha (Bound.unit h (symPacket X m))
  have v₂ := Bound.scale h hb (Bound.single c g u)
  apply (v₁.add v₂).weaken up
  rw [ExteriorPowers.ordinary_symmetric_top h X,add_mul,mul_assoc b,show q * symRadius c g X ^ m =
    u.val c g from div_mul_cancel₀ _ pos.ne']

end RayForms
#print axioms RayForms.RayTest
#print axioms RayForms.failure_open
