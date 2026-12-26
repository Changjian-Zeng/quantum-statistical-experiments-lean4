import DimensionBound

noncomputable section
namespace ExteriorPowers
open TraceStates BlockDiagMemory JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open PeakForms Real
variable [Fintype L] {I : Type*}

def PairTest (v : L → ℝ) (g : Packet L → ℝ) (M : I → ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ X Y : Packet L, Nonempty X.D → Nonempty Y.D → ∃ i,
    g X * traceValue (M i) (∑ j,v j) Y ≤ 2 * (g Y * traceValue (M i) (∑ j,v j) X)

def FiniteTest (v : L → ℝ) (g : Packet L → ℝ) (M : I → ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ (J : Type) [Fintype J] (W : J → Packet L), (∀ j, Nonempty (W j).D) →
    ∀ ε : ℝ, 0 < ε → ∃ i, ∀ j,
      |log (g (W j)) - log (traceValue (M i) (∑ l,v l) (W j))| < ε

omit [Fintype L] in
theorem type_product (X Y : Packet L) (n : ℕ) :
    (Fintype.card (symPacket X n).D : ℝ) * (Fintype.card (symPacket Y n).D : ℝ) ≤
      ((n:ℝ)+1)^(Fintype.card X.D + Fintype.card Y.D) := by
  rw [pow_add]
  exact mul_le_mul (sym_dim X n) (sym_dim Y n) (Nat.cast_nonneg _) (by positivity)

end ExteriorPowers
#print axioms ExteriorPowers.PairTest
#print axioms ExteriorPowers.FiniteTest
#print axioms ExteriorPowers.type_product
