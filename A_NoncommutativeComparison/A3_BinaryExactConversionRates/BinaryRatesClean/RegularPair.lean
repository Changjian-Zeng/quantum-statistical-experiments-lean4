import ExactPair
noncomputable section
namespace RegularBridge
open Matrix QuantumCommon QCert BlockDiagMemory WindowBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000

variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    {x : O → Sq I} {B : Sq I} {Z : Fin 2 → Sq I}

def basisK (x : O → Sq I) (l : I) : Matrix I O ℂ := Matrix.of fun a j => x j a l

def leftRep (x : O → Sq I) (T : Sq I) : Sq O :=
  Matrix.of fun i j => ((x i)ᴴ*T*x j).trace

def BasisOrtho (x : O → Sq I) : Prop := ∀ i j, ((x i)ᴴ*x j).trace = (1:Sq O) i j

omit [DecidableEq I] [Fintype O] in
theorem basis_gram (hx : BasisOrtho x) : ∑ l, (basisK x l)ᴴ * basisK x l = 1 := by
  ext i j : 1
  rw [← hx i j,Matrix.sum_apply]
  rfl

omit [DecidableEq I] [DecidableEq O] in
theorem basis_sum (x : O → Sq I) :
    ∑ l, basisK x l * (basisK x l)ᴴ = ∑ j, x j * (x j)ᴴ := by
  ext i j : 1
  simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,basisK,of_apply]
  rw [Finset.sum_comm]

omit [DecidableEq I] in
theorem basis_expand (hx : BasisOrtho x) {Y : Sq I}
    (hy : Y ∈ Submodule.span ℂ (Set.range x)) :
    ∑ i, ((x i)ᴴ*Y).trace • x i = Y := by
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨j,rfl⟩ := h
    unfold BasisOrtho at hx
    simp [hx,Matrix.one_apply,ite_smul]
  | zero => simp
  | add y z _ _ ih ky =>
    simp only [Matrix.mul_add,trace_add,add_smul,Finset.sum_add_distrib,ih,ky]
  | smul c y _ ih =>
    simp only [Matrix.mul_smul,trace_smul,smul_eq_mul,mul_smul,← Finset.smul_sum,ih]

omit [DecidableEq I] in
theorem basis_intertwine (hx : BasisOrtho x) {T : Sq I}
    (ht : ∀ j, T*x j ∈ Submodule.span ℂ (Set.range x)) (l : I) :
    basisK x l * leftRep x T = T * basisK x l := by
  ext a j : 1
  have e := congrArg (fun H : Sq I => H a l) (basis_expand hx (ht j))
  simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_assoc,
    Matrix.mul_apply,basisK,leftRep,of_apply,mul_comm] using e

theorem regular_pair (hx : BasisOrtho x) (hb : B.IsHermitian)
    (hn : B*(∑ j, x j*(x j)ᴴ)*B = 1) (hc : ∀ i, B*Z i = Z i*B)
    (he : ∀ i j, (B*Z i*B)*x j ∈ Submodule.span ℂ (Set.range x)) :
    let X := fun i => leftRep x (B*Z i*B)
    Exact Z X ∧ Exact X Z ∧ ((∀ i, IsQuantumState (Z i)) → ∀ i, IsQuantumState (X i)) :=
  exact_pair (basis_gram hx) hb (by rw [basis_sum,hn]) hc (fun i => basis_intertwine hx (he i))

end RegularBridge
#print axioms RegularBridge.basisK
#print axioms RegularBridge.leftRep
#print axioms RegularBridge.BasisOrtho
#print axioms RegularBridge.basis_gram
#print axioms RegularBridge.basis_sum
#print axioms RegularBridge.basis_expand
#print axioms RegularBridge.basis_intertwine
#print axioms RegularBridge.regular_pair
