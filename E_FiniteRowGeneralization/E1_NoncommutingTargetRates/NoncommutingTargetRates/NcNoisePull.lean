import NcReset
import NcManyRestrictTensor
import DcInitial

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {m : ℕ} {U Q D : Type} [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Fintype D] [DecidableEq D] {γ ε : ℝ}

omit [DecidableEq Q] [Fintype U] in
theorem noise_pull_add (h : U) (A B : Sq (U ⊕ Q)) :
    Inset Q (PullU h (A+B)) = Inset Q (PullU h A) + Inset Q (PullU h B) := by
  rw [pull_add,inset_add]

omit [DecidableEq Q] [Fintype U] in
theorem noise_pull_scale (h : U) (z : ℂ) (A : Sq (U ⊕ Q)) :
    Inset Q (PullU h (z • A)) = z • Inset Q (PullU h A) := by
  rw [pull_smul,inset_smul]

scoped notation "NoisePull" => (fun (Q : Type) {U : Type} [Fintype Q] [DecidableEq U]
    (h : U) =>
  (LinearMap.mk (AddHom.mk (fun A : Sq (U ⊕ Q) => Inset Q (PullU h A))
    (noise_pull_add h)) (noise_pull_scale h) : Sq (U ⊕ Q) →ₗ[ℂ] Sq (U ⊕ Q)))

omit [DecidableEq Q] in
theorem noise_pull_trace (h : U) (A : Sq (U ⊕ Q)) :
    (NoisePull Q h A).trace = A.trace := (inset_trace Q _).trans (pull_trace h A)

omit [DecidableEq Q] in
theorem noise_pull_supported (h : U) (A : Sq (U ⊕ Q)) :
    FloorP U Q * NoisePull Q h A = NoisePull Q h A := by
  change FloorP U Q * Inset Q (PullU h A) = Inset Q (PullU h A)
  simp [fromBlocks_multiply]

omit [DecidableEq Q] in
theorem noise_pull_fixed (h : U) {A : Sq (U ⊕ Q)} (ha : Aᴴ = A)
    (hs : FloorP U Q * A = A) : NoisePull Q h A = A := by
  have hr := congrArg Matrix.conjTranspose hs
  rw [conjTranspose_mul,floor_p_adj,ha] at hr
  have he : Inset Q (A.submatrix Sum.inl Sum.inl) = A := by
    conv_rhs => rw [← hr,← hs]
    ext (a|a) (b|b) <;>
      simp [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply,ite_mul,mul_ite]
  conv_lhs => rw [← he]
  exact (congrArg (fun B : Sq U => Inset Q B) (pull_inset Q h _)).trans he

omit [Fintype U] in
theorem noise_q_trace (a b : U ⊕ Q) :
    ((single a b (1:ℂ)).submatrix Sum.inr Sum.inr).trace = (1 - FloorP U Q) a b := by
  cases a <;> cases b <;>
    simp [Matrix.trace,Matrix.diag,Matrix.single_apply,Matrix.one_apply,ite_and,eq_comm]

omit [Fintype U] in
theorem noise_pull_choi (Q : Type) [Fintype Q] [DecidableEq Q] (h : U) :
    choiOnPairs (NoisePull Q h) =
      vecProj (FloorVec (FloorP U Q)) +
      (1 - FloorP U Q) ⊗ₖ single (Sum.inl h : U ⊕ Q) (Sum.inl h) (1:ℂ) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  change Inset Q (PullU h (single a b (1:ℂ))) x y = _
  dsimp only
  rw [noise_q_trace]
  cases x <;> cases y <;> cases a <;> cases b <;>
    simp [vecProj_apply,kroneckerMap_apply,Matrix.single_apply,Matrix.one_apply,
      ite_and,eq_comm] <;> split_ifs <;> simp_all

end NoncommutingTargetRates
