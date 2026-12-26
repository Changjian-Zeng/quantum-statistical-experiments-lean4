import OrdinaryLaw
import FrameComplete

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 500000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem frame_unitary_order (h : Ordinary c g) (X Y : Packet L)
    (U : Matrix Y.D X.D ℂ) (a : Uᴴ*U = 1) (b : U*Uᴴ = 1)
    (le : ∀ i, U * X.val i * Uᴴ ≤ Y.val i) : g X ≤ g Y := by
  have inj : Function.Injective U.mulVec := by
    have inv : Function.LeftInverse Uᴴ.mulVec U.mulVec := by
      intro x
      rw [Matrix.mulVec_mulVec,a,Matrix.one_mulVec]
    exact inv.injective
  let T := fun i => Uᴴ * Y.val i * U
  have hp (i : L) : (T i).PosDef := (Y.hp i).conjTranspose_mul_mul_same inj
  have eq : g (packetOf T hp) = g Y := by
    apply h.unitary (packetOf T hp) Y U a b
    intro i
    change U * (Uᴴ * Y.val i * U) = Y.val i * U
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,b,Matrix.one_mul]
  refine (h.mono X.hp hp ?_).trans_eq eq
  intro i
  have t := (Matrix.le_iff.mp (le i)).conjTranspose_mul_mul_same U
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,a,Matrix.one_mul,
    Matrix.mul_assoc (X.val i),a,Matrix.mul_one] at t
  exact Matrix.le_iff.mpr t

theorem frame_split_form {D E O : Type} [Fintype D] [Fintype E]
    (V : Matrix O D ℂ) (W : Matrix O E ℂ) (A : Sq D) (B : Sq E) :
    fromCols V W * fromBlocks A 0 0 B * (fromCols V W)ᴴ = V*A*Vᴴ + W*B*Wᴴ := by
  simp [conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]

theorem frame_sum (h : Ordinary c g) (X Z Y : Packet L)
    (V : Matrix Y.D X.D ℂ) (W : Matrix Y.D Z.D ℂ)
    (a : (fromCols V W)ᴴ * (fromCols V W) = 1)
    (b : (fromCols V W) * (fromCols V W)ᴴ = 1)
    (le : ∀ i, V * X.val i * Vᴴ + W * Z.val i * Wᴴ ≤ Y.val i) : g X + g Z ≤ g Y := by
  rw [← h.add]
  apply frame_unitary_order h (X.sum Z) Y (fromCols V W) a b
  exact fun i => (frame_split_form V W (X.val i) (Z.val i)).trans_le (le i)

end CongruentForms
#print axioms CongruentForms.frame_unitary_order
#print axioms CongruentForms.frame_split_form
#print axioms CongruentForms.frame_sum
