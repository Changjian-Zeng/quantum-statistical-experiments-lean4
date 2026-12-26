import RadiusRoots
import InstrumentClosed
import RadiusValue
import FormRate
import RadiusScale
import RadiusOrder
noncomputable section
namespace CongruentForms
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1200000
open JointGrid SingleSign Filter Topology
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

structure RadiusLaws (c : L → ℝ) (g : Packet L → ℝ) : Prop where
  unit : symRadius c g (Packet.one L) = 1
  positive : ∀ X, 0 < symRadius c g X ↔ Nonempty X.D
  value : ∀ X, symRadius c g X ^ (∑ i,c i) ≤ g X
  scale : ∀ (s : L → ℝ) (hs : ∀ i, 0 < s i) (X : Packet L),
    symRadius c g (stretchBy s hs X) = weightFactor c s * symRadius c g X
  unitary : ∀ X Y : Packet L, ∀ U : Matrix Y.D X.D ℂ, Uᴴ*U = 1 → U*Uᴴ = 1 →
    (∀ i, U * X.val i = Y.val i * U) → symRadius c g X = symRadius c g Y
  cover : ∀ {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (X : Packet L) (Y : J → Packet L) (U : ∀ j, Matrix (Y j).D X.D ℂ) {s : J → L → ℝ},
    (∀ j i, 0 ≤ s j i) → Covers g (∑ j, (U j)ᴴ * U j) →
    (∀ j i, U j * X.val i * (U j)ᴴ ≤ s j i • (Y j).val i) →
    symRadius c g X ≤ ∑ j, weightFactor c (s j) * symRadius c g (Y j)

theorem radius_laws (h : Ordinary c g) : RadiusLaws c g :=
  ⟨radius_unit h,radius_pos_iff h,radius_value h,radius_stretch h,radius_unitary h,
    fun X Y U _ hs => instrument_closed h X Y U hs⟩

variable [DecidableEq L]

theorem instrument_reading (hw : OpenPowers w) (r : Reading w f) :
    ∃ (P : L → Prop) (_ : DecidablePred P), (∃ i, P i) ∧
      ∃ c g T, Admissible (selected w P) c g T ∧ RadiusLaws c g ∧
        ∀ X, f X = g (T (trim P X)) := by
  obtain ⟨P,d,hP,v,u,T,H,e⟩ := represent_reading hw r
  exact ⟨P,d,hP,v,u,T,H,radius_laws H.1,e⟩

theorem tensor_tests (X Y : Packet L) (a b : ℕ) :
    FormTests w X Y (fun x y => x ^ a ≤ y ^ b) ↔
      ∀ (P : L → Prop) [DecidablePred P], (∃ i, P i) →
        ∀ c g T, Admissible (selected w P) c g T → RadiusLaws c g →
          g ((T (trim P X)).tensor a) ≤ g ((T (trim P Y)).tensor b) := by
  constructor
  · intro h P d hp v u T H _
    rw [ordinary_power H.1,ordinary_power H.1]
    exact h P hp v u T H
  · intro h P d hp v u T H
    have e := h P hp v u T H (radius_laws H.1)
    rw [ordinary_power H.1,ordinary_power H.1] at e
    exact e

end CongruentForms
#print axioms CongruentForms.RadiusLaws
#print axioms CongruentForms.radius_laws
#print axioms CongruentForms.instrument_reading
#print axioms CongruentForms.tensor_tests
