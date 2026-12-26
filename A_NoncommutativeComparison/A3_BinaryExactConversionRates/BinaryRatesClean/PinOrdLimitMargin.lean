import PinOrdLimitTypes
import PowerColumn

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert MeasureTheory Topology Filter Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
set_option maxHeartbeats 1800000

open CongruentForms BlockDiagMemory TargetForms
open scoped MatrixOrder ComplexOrder Kronecker
variable {I : Type} [Fintype I]

def margin (A : Sq (I × I)) : Sq I :=
  ∑ k, A.submatrix (fun i => (i,k)) (fun i => (i,k))

theorem margin_entry (A : Sq (I × I)) (i j : I) :
    margin A i j = ∑ k, A (i,k) (j,k) := Matrix.sum_apply _ _ _ _

theorem margin_trace (A : Sq (I × I)) : (margin A).trace = A.trace := by
  simp only [Matrix.trace,diag_apply,margin_entry,Fintype.sum_prod_type]

theorem margin_nonneg {A : Sq (I × I)} (h : A.PosSemidef) : 0 ≤ margin A :=
  Finset.sum_nonneg fun k _ => (h.submatrix (fun i => (i,k))).nonneg

theorem margin_mono {A B : Sq (I × I)} (h : A ≤ B) : margin A ≤ margin B := by
  apply Finset.sum_le_sum
  intro k _
  exact Matrix.le_iff.mpr ((Matrix.le_iff.mp h).submatrix (fun i => (i,k)))

def flat (M : Sq I) : I × I → ℂ := fun p => M p.1 p.2

theorem margin_flat (M : Sq I) :
    margin (vecMulVec (flat M) (star (flat M))) = M * Mᴴ := by
  ext i j : 1
  rw [margin_entry]
  rfl

variable [DecidableEq I]

theorem margin_left (A : Sq (I × I)) (B : Sq I) :
    margin ((B ⊗ₖ (1 : Sq I)) * A) = B * margin A := by
  ext i j : 1
  rw [margin_entry,Matrix.mul_apply]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply,
    margin_entry,Finset.mul_sum,mul_ite,ite_mul]
  rw [Finset.sum_comm]

theorem margin_right (A : Sq (I × I)) (B : Sq I) :
    margin (A * (B ⊗ₖ (1 : Sq I))) = margin A * B := by
  ext i j : 1
  rw [margin_entry,Matrix.mul_apply]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply,
    margin_entry,Finset.sum_mul,mul_ite]
  rw [Finset.sum_comm]

omit [DecidableEq I] in
theorem projected_outer {P : Sq I} (h : P.IsHermitian) (e : P*P = P)
    {x : I → ℂ} (a : P *ᵥ x = x) (b : star x ⬝ᵥ x = 1) :
    vecMulVec x (star x) ≤ P := by
  let X := vecMulVec x (star x)
  have t : Xᴴ = X := by unfold X; rw [conjTranspose_vecMulVec,star_star]
  have u : X * X = X := by unfold X; rw [vecMulVec_mul_vecMulVec,b,one_smul]
  have p : P * X = X := by unfold X; rw [Matrix.mul_vecMulVec,a]
  have q : X * P = X := by simpa only [conjTranspose_mul,t,h.eq] using congrArg Matrix.conjTranspose p
  have k := Matrix.posSemidef_self_mul_conjTranspose (P-X)
  rw [conjTranspose_sub,h.eq,t,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,e,q,p,u,
    sub_self,sub_zero] at k
  exact Matrix.le_iff.mpr k

end PinOrd
#print axioms PinOrd.margin
#print axioms PinOrd.margin_entry
#print axioms PinOrd.margin_trace
#print axioms PinOrd.margin_nonneg
#print axioms PinOrd.margin_mono
#print axioms PinOrd.flat
#print axioms PinOrd.margin_flat
#print axioms PinOrd.margin_left
#print axioms PinOrd.margin_right
#print axioms PinOrd.projected_outer
