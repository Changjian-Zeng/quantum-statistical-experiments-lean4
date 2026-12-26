import RectangularOrder
import StackFinite
import StackWeight
noncomputable section
namespace CongruentForms
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 550000
open JointGrid SingleSign Filter Topology
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

def Covers (g : Packet L → ℝ) (A : Sq D) : Prop :=
  A = 1 ∨ (1 ≤ A ∧ Expanding g)

theorem cover_order (h : Ordinary c g) (X Y : Packet L)
    (V : Matrix Y.D X.D ℂ) (hv : Covers g (Vᴴ*V))
    (le : ∀ i, V*X.val i*Vᴴ ≤ Y.val i) : g X ≤ g Y := by
  rcases hv with a|⟨a,b⟩
  · exact isometric_order h X Y V a le
  exact expanding_order h b X Y V a le

theorem stack_order {J : Type} [Fintype J] [Nonempty J]
    (h : Ordinary c g) (X : Packet L) (Y : J → Packet L)
    (U : ∀ j, Matrix (Y j).D X.D ℂ) (q : J → L → ℝ) (hq : ∀ j i, 0 < q j i)
    (hv : Covers g (∑ j, (U j)ᴴ*U j))
    (le : ∀ j i, U j * X.val i * (U j)ᴴ ≤ q j i • (Y j).val i) :
    g X ≤ (Fintype.card J : ℝ) ^ (∑ i, c i) *
      ∑ j, weightFactor c (q j) ^ (∑ i, c i) * g (Y j) := by
  let Z := fun j => stretchBy (q j) (hq j) (Y j)
  obtain ⟨P,V,gram,val,bound⟩ := stack_finite h X Z U le Finset.univ Finset.univ_nonempty
  let n := (Fintype.card J : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have cv : Covers g (Vᴴ*V) := by rwa [gram]
  simp only [Finset.card_univ] at bound
  have cmp := cover_order h X
    (packetOf (fun i => n • P.val i) (fun i => (P.hp i).smul hn)) V cv bound
  rw [scale_uniform h P hn,val] at cmp
  simp only [Z,stretch_value h] at cmp
  exact cmp

end CongruentForms
#print axioms CongruentForms.Covers
#print axioms CongruentForms.cover_order
#print axioms CongruentForms.stack_order
