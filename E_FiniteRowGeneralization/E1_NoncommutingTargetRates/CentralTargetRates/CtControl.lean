import CtLift

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Finset Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder ENNReal Kronecker
variable {T I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J}

variable {U G : Type} [Fintype U] [Fintype G] [DecidableEq G]

theorem flag_projection (t : G) :
    ∃ P : CPMap (G × I) I,
      P.krausSum = (diagonal (fun j => ite (j = t) (1:ℂ) 0)) ⊗ₖ (1 : Sq I) ∧
      ∀ (x : G → ℂ) A, P.apply (diagonal x ⊗ₖ A) = x t • A := by
  let K : Matrix I (G × I) ℂ := Matrix.of fun i r => ite (r = (t,i)) 1 0
  refine ⟨⟨1,fun _ => K⟩,?_,?_⟩
  · ext ⟨g,i⟩ ⟨b,j⟩
    by_cases h : g = t <;> by_cases he : b = t <;>
      simp [CPMap.krausSum,K,Matrix.mul_apply,kroneckerMap_apply,Matrix.one_apply,h,he,
        Matrix.diagonal_apply,mul_ite,Ne.symm]
  intro x A
  ext i j
  simp [CPMap.apply,K,Matrix.mul_apply,ite_mul,mul_ite,kroneckerMap_apply]

theorem flag_channel (P : G → U → CPMap I J)
    (hp : ∀ t, ∑ u, (P t u).krausSum = 1) :
    ∃ Q : U → CPMap (G × I) J, (∑ u, (Q u).krausSum) = 1 ∧
      ∀ u (x : G → ℂ) A, (Q u).apply (diagonal x ⊗ₖ A) = ∑ t, x t • (P t u).apply A := by
  choose F hf hf' using flag_projection (I := I) (G := G)
  choose L hl hl' using fun u t => chain_cp (F t) (P t u)
  choose Q hq hq' using fun u => trim_gather (L u)
  refine ⟨Q,?_,?_⟩
  · simp_rw [hq,hl]
    rw [sum_comm]
    simp_rw [back_sum,hp,back_one,hf]
    rw [right_sum,show (∑ t : G, diagonal fun j => ite (j = t) (1:ℂ) 0) = 1 from by
      ext i j; by_cases h : i = j <;> simp [Matrix.sum_apply,Matrix.one_apply,h],
      one_kronecker_one]
  intro u x A
  simp only [hq',hl',hf',CPMap.apply_smul]

end CentralTargetRates
