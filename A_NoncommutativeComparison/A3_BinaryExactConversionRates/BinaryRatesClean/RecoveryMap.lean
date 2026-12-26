import AlgebraRead

noncomputable section
namespace RegularBridge
open Matrix QuantumCommon QCert BlockDiagMemory WindowBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I F : Type} [Fintype I] [Fintype F] [DecidableEq I] [DecidableEq F]
    {x : F → Sq I}

def recover (x : F → Sq I) (hx : BasisOrtho x) : CPTPMap F I :=
  kraus_channel (basisK x) (basis_gram hx)

def shrink (x : F → Sq I) (hx1 : (1 : Sq I) ∈ Submodule.span ℂ (Set.range x)) :
    CPTPMap I F :=
  kraus_channel (fun j => (basisK x j)ᴴ * center_scale x)
    (compress_normal (center_scale_herm x) (by rw [basis_sum]; exact center_scale_norm hx1))

theorem recover_expand (hx : BasisOrtho x) (A : Sq F) :
    (recover x hx).apply A = ∑ j, ∑ i, A i j • (x i * (x j)ᴴ) := by
  rw [recover,kraus_channel_apply]
  ext a b : 1
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,basisK,
    Matrix.of_apply,conjTranspose_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem recover_mem (hx : BasisOrtho x)
    (hm : ∀ {U V}, U ∈ Submodule.span ℂ (Set.range x) → V ∈ Submodule.span ℂ (Set.range x) →
      U*V ∈ Submodule.span ℂ (Set.range x))
    (hs : ∀ {U}, U ∈ Submodule.span ℂ (Set.range x) → Uᴴ ∈ Submodule.span ℂ (Set.range x))
    (A : Sq F) : (recover x hx).apply A ∈ Submodule.span ℂ (Set.range x) := by
  have gen (j : F) : x j ∈ Submodule.span ℂ (Set.range x) :=
    Submodule.subset_span (Set.mem_range_self j)
  rw [recover_expand]
  exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (hm (gen i) (hs (gen j)))

theorem regular_dual {E : Type} [Fintype E] {R : E → Matrix I F ℂ}
    (hr : ∑ j, (R j)ᴴ*R j = 1) (Y : Sq I) :
    meanDualApply (kraus_channel R hr) Y = ∑ j, (R j)ᴴ * Y * R j := by
  unfold meanDualApply kraus_channel
  rw [← (Fintype.equivFin E).sum_comp]
  simp only [Equiv.symm_apply_apply]

theorem recover_dual (hx : BasisOrtho x) (T : Sq I) :
    meanDualApply (recover x hx) T = leftRep x T := by
  rw [recover,regular_dual]
  ext i j : 1
  rw [Matrix.sum_apply]
  rfl

theorem shrink_dual (hx1 : (1 : Sq I) ∈ Submodule.span ℂ (Set.range x)) (T : Sq F) :
    meanDualApply (shrink x hx1) T =
      center_scale x * (∑ j, basisK x j * T * (basisK x j)ᴴ) * center_scale x := by
  rw [shrink,regular_dual,Matrix.mul_sum,Matrix.sum_mul]
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,center_scale_herm,Matrix.mul_assoc]

end RegularBridge
#print axioms RegularBridge.recover
#print axioms RegularBridge.shrink
#print axioms RegularBridge.recover_expand
#print axioms RegularBridge.recover_mem
#print axioms RegularBridge.regular_dual
#print axioms RegularBridge.recover_dual
#print axioms RegularBridge.shrink_dual
