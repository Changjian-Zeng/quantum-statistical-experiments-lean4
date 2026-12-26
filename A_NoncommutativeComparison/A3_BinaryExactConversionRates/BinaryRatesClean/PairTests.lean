import ReadTensor
import RemainderMap

noncomputable section
namespace AnchorLift
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 5000000

open Matrix QuantumCommon QCert BlockDiagMemory WordFixed RegularBridge WindowBridge
open ConsumerShift ConsumerColumn ConsumerResolvent TernaryLift Real
open scoped Kronecker

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n : ℕ} {h g t : ℝ}

open JointGrid
variable {X W : Packet (Fin 2)} {f : Packet (Fin 2) → ℝ} {α c d : ℝ}

def splitScale (X : Packet (Fin 2)) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Packet (Fin 2) where
  D := X.D
  val := fun i => (if i = 0 then a else b) • X.val i
  hp := fun i => (X.hp i).smul (by split <;> assumption)

structure PowerTest (α : ℝ) (f : Packet (Fin 2) → ℝ) : Prop where
  lt : α < 1
  ne : α ≠ 0
  pos : ∀ X : Packet (Fin 2), (∀ i, IsQuantumState (X.val i)) → 0 < f X
  add : ∀ X W, f (Packet.sum X W) = f X + f W
  mul : ∀ X W, f (Packet.prod X W) = f X * f W
  scale : ∀ X a b ha hb, f (splitScale X a b ha hb) = a ^ α * b ^ (1-α) * f X
  mono : ∀ {X W : Packet (Fin 2)}, Exact X.val W.val → α * f X ≤ α * f W

structure TraceTest (f : Packet (Fin 2) → ℝ) : Prop where
  add : ∀ X W, f (Packet.sum X W) = f X + f W
  prod : ∀ X W : Packet (Fin 2), (∀ i, IsQuantumState (X.val i)) → (∀ i, IsQuantumState (W.val i)) →
    f (Packet.prod X W) = f X + f W
  scale : ∀ X a b ha hb, IsQuantumState (X.val 1) →
    f (splitScale X a b ha hb) = b * (f X + log (b/a))
  mono : ∀ {X W : Packet (Fin 2)}, Exact X.val W.val → f W ≤ f X

theorem two_parts {Φ : CPTPMap X.D W.D} (a : Φ.apply (X.val 1) = W.val 1)
    (b : Φ.apply (X.val 0) ≤ exp d • W.val 0) (lt : d < t) (st : IsQuantumState (W.val 1)) :
    ∃ R : Packet (Fin 2), IsQuantumState (R.val 1) ∧
      ∀ ε : ℝ, ∀ ep : 0 < ε, ∀ el : ε < 1,
      Exact ((splitScale X (exp (-t)) (1-ε) (exp_pos _) (sub_pos.mpr el)).sum
        (splitScale R 1 ε one_pos ep)).val W.val := by
  let R : Packet (Fin 2) :=
    { D := W.D
      val := fun i => if i = 0 then W.val 0 - exp (-t) • Φ.apply (X.val 0) else W.val 1
      hp := fun i => by split
                        · exact remaining_pos (W.hp 0) b lt
                        · exact W.hp 1 }
  refine ⟨R,by simpa [R] using st,fun ε ep el => ?_⟩
  obtain ⟨Ψ,e⟩ := remaining_exact (Z := X.val) (Y := W.val) a t ε
  refine ⟨Ψ,fun i => ?_⟩
  specialize e i
  fin_cases i <;> simp [splitScale,Packet.sum,R] at e ⊢ <;> exact e

end AnchorLift
#print axioms AnchorLift.splitScale
#print axioms AnchorLift.PowerTest
#print axioms AnchorLift.TraceTest
#print axioms AnchorLift.two_parts
