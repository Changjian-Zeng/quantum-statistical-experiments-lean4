import QuantumCommon.BinaryPTP
import QuantumCommon.RepairBlock
import QuantumCommon.SpanConst

noncomputable section
namespace NestTensor
open Matrix QuantumCommon BlockDiagMemory QCert
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq J}

structure Rows where
  D : Type
  [fd : Fintype D]
  [dd : DecidableEq D]
  val : Fin 2 → Sq D
  state : ∀ i, IsQuantumState (val i)

attribute [instance] Rows.fd Rows.dd

omit [DecidableEq I] [DecidableEq J] in
theorem tensor_state (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    ∀ i, IsQuantumState (X i ⊗ₖ Y i) := fun i =>
  ⟨(hx i).1.kronecker (hy i).1,by rw [trace_kronecker,(hx i).2,(hy i).2,one_mul]⟩

def Rows.product (x y : Rows) : Rows where
  D := x.D × y.D
  val := fun i => x.val i ⊗ₖ y.val i
  state := tensor_state x.state y.state

def Rows.blank : Rows where
  D := Unit
  val := fun _ => 1
  state := fun _ => ⟨Matrix.PosSemidef.one,by simp⟩

def Mutual (x y : Rows) : Prop := Exact x.val y.val ∧ Exact y.val x.val

theorem reindex {x y : Rows} (e : x.D ≃ y.D)
    (p : ∀ i, (y.val i).submatrix e e = x.val i) : Mutual x y := by
  refine ⟨⟨relabel e (Equiv.refl y.D) (CPTPMap.id y.D),fun i => ?_⟩,
    ⟨relabel (Equiv.refl y.D) e (CPTPMap.id y.D),fun i => ?_⟩⟩
  · rw [← p,relabel_apply,CPTPMap.id_apply]
    rfl
  have g := relabel_apply (Equiv.refl y.D) e (CPTPMap.id y.D) (y.val i)
  rw [CPTPMap.id_apply,p] at g
  exact g

theorem swap (x y : Rows) : Mutual (x.product y) (y.product x) := by
  apply reindex (Equiv.prodComm x.D y.D)
  intro i
  ext a b : 1
  exact mul_comm _ _

theorem regroup (x y z : Rows) :
    Mutual ((x.product y).product z) (x.product (y.product z)) := by
  apply reindex (Equiv.prodAssoc x.D y.D z.D)
  intro i
  ext a b : 1
  exact (mul_assoc _ _ _).symm

theorem unit_right (x : Rows) : Mutual (x.product Rows.blank) x := by
  apply reindex (Equiv.prodPUnit x.D)
  intro i
  ext a b : 1
  change x.val i a.1 b.1 = x.val i a.1 b.1 * (1:Sq Unit) a.2 b.2
  have h (u v : Unit) : (1:Sq Unit) u v = 1 := by simp
  exact (mul_one _).symm.trans (congrArg (_ * ·) (h a.2 b.2).symm)

end NestTensor
#print axioms NestTensor.Rows
#print axioms NestTensor.tensor_state
#print axioms NestTensor.Rows.product
#print axioms NestTensor.Rows.blank
#print axioms NestTensor.Mutual
#print axioms NestTensor.reindex
#print axioms NestTensor.swap
#print axioms NestTensor.regroup
#print axioms NestTensor.unit_right