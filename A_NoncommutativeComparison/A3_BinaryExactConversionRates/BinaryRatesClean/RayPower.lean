import BoundScale
import SplitPure
import RayProduct
import SymmetricLaw
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}

open ExteriorPowers

def PowerBound (c : L → ℝ) (g : Packet L → ℝ) (X : Packet L) (x : X.D → ℂ)
    (n : ℕ) (r : ℝ) : Prop :=
  Bound c g (symPacket X n) (effect (pureCoord n x)) (r * symRadius c g X ^ n)

variable {x : X.D → ℂ} {a b : ℝ} {m n : ℕ}

theorem PowerBound.mono (h : Ordinary c g) (p : PowerBound c g X x n a) (le : a ≤ b) :
    PowerBound c g X x n b :=
  Bound.weaken p le_rfl (mul_le_mul_of_nonneg_right le (pow_nonneg (sym_nonneg h X) _))

theorem PowerBound.add (h : Ordinary c g) (p : PowerBound c g X x m a)
    (q : PowerBound c g X x n b) : PowerBound c g X x (m+n) (a*b) := by
  let V := binarySplit X.D m n
  have u := Bound.prod h (RegularBridge.pure_pos (pureCoord m x))
    (RegularBridge.pure_pos (pureCoord n x)) p q
  have k := Bound.pull (X:=symPacket X (m+n)) u V (fun i => binary_order (X.hp i) m n)
  exact k.weaken (binary_pure x m n).ge (by rw [pow_add]; exact le_of_eq (by ring))

theorem PowerBound.power (h : Ordinary c g) (p : PowerBound c g X x m a)
    (n : ℕ) (hn : 0 < n) : PowerBound c g X x (m*n) (a^n) := by
  induction n,hn using Nat.le_induction with
  | base => simpa using p
  | succ k _ ih =>
    rw [Nat.mul_succ,pow_succ]
    exact ih.add h p

end RayForms
#print axioms RayForms.PowerBound
#print axioms RayForms.PowerBound.mono
#print axioms RayForms.PowerBound.add
#print axioms RayForms.PowerBound.power
