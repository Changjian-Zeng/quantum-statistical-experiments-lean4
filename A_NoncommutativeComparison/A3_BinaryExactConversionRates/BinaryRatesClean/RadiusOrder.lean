import SymRadius

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 650000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem radius_compare (h : Ordinary c g) (X Y : Packet L)
    (le : ∀ n : ℕ, 0 < n → g (symPacket X n) ≤ g (symPacket Y n)) :
    symRadius c g X ≤ symRadius c g Y :=
  (sym_maximum h Y).2 ⟨sym_nonneg h X, fun n hn =>
    ((sym_maximum h X).1.2 n hn).trans (le n hn)⟩

theorem radius_isometry (h : Ordinary c g) (X Y : Packet L) (V : Matrix Y.D X.D ℂ)
    (hv : Vᴴ*V = 1) (le : ∀ i, V*X.val i*Vᴴ ≤ Y.val i) :
    symRadius c g X ≤ symRadius c g Y := by
  apply radius_compare h X Y
  intro n _
  apply isometric_order h (symPacket X n) (symPacket Y n) (symAct V n)
  · change (symAct V n)ᴴ * symAct V n = 1
    rw [symAct_star,symAct_mul,hv,symAct_one]
  · intro i
    change symAct V n * symAct (X.val i) n * (symAct V n)ᴴ ≤ symAct (Y.val i) n
    rw [symAct_star,symAct_mul,symAct_mul]
    exact symAct_mono ((X.hp i).posSemidef.mul_mul_conjTranspose_same V) (le i) n

theorem radius_expansion (h : Ordinary c g) (e : Expanding g) (X Y : Packet L)
    (V : Matrix Y.D X.D ℂ) (hv : 1 ≤ Vᴴ*V) (le : ∀ i, V*X.val i*Vᴴ ≤ Y.val i) :
    symRadius c g X ≤ symRadius c g Y := by
  apply radius_compare h X Y
  intro n _
  apply stretch_order (isometric_order h) e (symPacket X n) (symPacket Y n) (symAct V n)
  · change 1 ≤ (symAct V n)ᴴ * symAct V n
    rw [symAct_star,symAct_mul,← symAct_one X.D n]
    exact symAct_mono PosSemidef.one hv n
  · intro i
    change symAct V n * symAct (X.val i) n * (symAct V n)ᴴ ≤ symAct (Y.val i) n
    rw [symAct_star,symAct_mul,symAct_mul]
    exact symAct_mono ((X.hp i).posSemidef.mul_mul_conjTranspose_same V) (le i) n

theorem radius_unitary (h : Ordinary c g) (X Y : Packet L) (U : Matrix Y.D X.D ℂ)
    (a : Uᴴ*U = 1) (b : U*Uᴴ = 1) (eq : ∀ i, U * X.val i = Y.val i * U) :
    symRadius c g X = symRadius c g Y := by
  apply le_antisymm
  · apply radius_isometry h X Y U a
    intro i
    rw [eq i,Matrix.mul_assoc,b,Matrix.mul_one]
  · apply radius_isometry h Y X Uᴴ (by rw [conjTranspose_conjTranspose,b])
    intro i
    rw [conjTranspose_conjTranspose,Matrix.mul_assoc,← eq i,← Matrix.mul_assoc,a,Matrix.one_mul]

end CongruentForms
#print axioms CongruentForms.radius_compare
#print axioms CongruentForms.radius_isometry
#print axioms CongruentForms.radius_expansion
#print axioms CongruentForms.radius_unitary
