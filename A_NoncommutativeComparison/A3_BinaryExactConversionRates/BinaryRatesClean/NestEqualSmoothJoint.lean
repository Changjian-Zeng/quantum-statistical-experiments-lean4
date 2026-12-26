import NestEqualStep
import WeakAll
import MixedTargets
import NestStrictMonoidCore

noncomputable section
namespace NestTensor
open Matrix QuantumCommon QCert BlockDiagMemory ArcRates Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq J}

theorem reset_joint (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (d : ℝ) (hd : d ∈ Set.Ioo (0:ℝ) 1) :
    Exact (mixedTarget (X 0 ⊗ₖ Y 0) (X 1 ⊗ₖ Y 1) (d^2))
      (fun i => mixedTarget (X 0) (X 1) d i ⊗ₖ mixedTarget (Y 0) (Y 1) d i) := by
  obtain ⟨U,u⟩ := constant_state_channel I _ (hx 1)
  obtain ⟨V,v⟩ := constant_state_channel J _ (hy 1)
  obtain ⟨S,s⟩ := NestEqual.convex_channel (CPTPMap.id (I × J))
    (kronChannel (CPTPMap.id I) V) (sub_nonneg.mpr hd.2.le) hd.1.le (sub_add_cancel _ _)
  have p : 0 < 1+d := by linarith [hd.1]
  have q : 1/(1+d) + d/(1+d) = 1 := by rw [← add_div,div_self p.ne']
  obtain ⟨T,t⟩ := NestEqual.convex_channel S (kronChannel U (CPTPMap.id J))
    (div_nonneg zero_le_one p.le) (div_nonneg hd.1.le p.le) q
  have r (i : Fin 2) : T.apply (X i ⊗ₖ Y i) =
      (1/(1+d)) • ((1-d) • (X i ⊗ₖ Y i) + d • (X i ⊗ₖ Y 1)) +
      (d/(1+d)) • (X 1 ⊗ₖ Y i) := by
    rw [t,s,kron_apply,kron_apply,u,v,(hx i).2,(hy i).2,one_smul,one_smul,
      CPTPMap.id_apply,CPTPMap.id_apply,CPTPMap.id_apply]
  have a : T.apply (X 1 ⊗ₖ Y 1) = X 1 ⊗ₖ Y 1 := by
    rw [r,← add_smul,sub_add_cancel,one_smul,← add_smul,q,one_smul]
  refine ⟨T,fun i => ?_⟩
  fin_cases i
  · change T.apply (firstMix (X 0 ⊗ₖ Y 0) (X 1 ⊗ₖ Y 1) (d^2)) =
      firstMix (X 0) (X 1) d ⊗ₖ firstMix (Y 0) (Y 1) d
    have b : 1-d^2 = (1-d)*(1+d) := by ring
    rw [firstMix,T.apply_add,← Complex.coe_smul,← Complex.coe_smul,
      T.apply_smul,T.apply_smul,Complex.coe_smul,Complex.coe_smul,a,r,b,
      mul_smul,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ p.ne',
      mul_div_cancel₀ _ p.ne',one_smul]
    simp only [firstMix,add_kronecker,kronecker_add,smul_kronecker,kronecker_smul]
    module
  · exact a

#print axioms NestEqual.convex_channel

end NestTensor
#print axioms NestTensor.reset_joint
