import QuantumCommon.SpinGraft
import QuantumCommon.SpinMult

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open scoped Kronecker

structure SpinForest (n : ℕ) where
  I : Type
  inst : Fintype I
  d : I → ℕ
  z : I → ℕ
  size : ∀ i, d i + 2*z i = n
  U : ∀ i, Matrix (Fin n → Fin 2) (Fin (d i+1)) ℂ
  unit : ∀ i, (U i)ᴴ * U i = 1
  full : ∑ i, U i * (U i)ᴴ = 1
  count : ∀ b, 2*b≤n → (∑ i, if z i=b then 1 else 0 : ℕ) = spinMult n b
  act : ∀ A M, spinActs A M → ∀ i,
    tensorPowerMat A n * U i = U i * (A.det ^ z i • M (d i))

attribute [instance] SpinForest.inst

def spinEmpty : SpinForest 0 where
  I := Unit
  inst := inferInstance
  d := fun _ => 0
  z := fun _ => 0
  size := by simp
  U := fun _ => spinLift 0
  unit := fun _ => spin_lift_unit _
  full := by
    rw [Fintype.sum_unique]
    ext x y
    have he : x = y := Subsingleton.elim _ _
    subst y
    simp [Matrix.mul_apply, spinLift,spinCount]
  count := by
    intro b hb
    have : b=0 := by omega
    subst b
    simp [spinMult]
  act := by
    intro A M ha i
    simpa using ha.2.2.2.2 0

theorem spin_branch_step {n h z : ℕ} (B : SpinBranch h)
    (U : Matrix (Fin n → Fin 2) (Fin (h+1)) ℂ)
    (A M) (ha : spinActs A M)
    (hu : tensorPowerMat A n * U = U * (A.det^z • M h)) (j : B.I) :
    tensorPowerMat A (n+1) * (spinGraft U * B.U j) =
      (spinGraft U * B.U j) * (A.det^(z+B.z j) • M (B.d j)) := by
  rw [← Matrix.mul_assoc, spin_graft_action U A _ hu, Matrix.mul_assoc,
    Matrix.smul_mul, B.act A M ha, Matrix.mul_smul, Matrix.mul_assoc, pow_add, mul_smul]
  simp only [Matrix.mul_smul]

end QuantumCommon
