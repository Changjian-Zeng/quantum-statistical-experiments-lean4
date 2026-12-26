import VectorConclusion

noncomputable section
namespace TargetForms
open Matrix QCert QuantumCommon BlockDiagMemory CongruentForms RayForms
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1200000

variable {D E : Type}

def fullVec (n : ℕ) (J : Matrix (Fin n → E) (Fin n → D) ℂ) : (Fin n → D × E) → ℂ :=
  fun w => J (Prod.snd ∘ w) (Prod.fst ∘ w)

theorem full_unpack (n : ℕ) (J : Matrix (Fin n → E) (Fin n → D) ℂ) :
    RayForms.unpack (fullVec n J) = J := rfl

theorem full_surjective (D E : Type) (n : ℕ) :
    Function.Surjective (fullVec (D := D) (E := E) n) :=
  fun j => ⟨RayForms.unpack j,rfl⟩

variable [Fintype D] [Fintype E]

theorem full_kernel (A : Sq D) (B : Sq E) (n : ℕ) (J : Matrix (Fin n → E) (Fin n → D) ℂ) :
    RayForms.unpack (tensorPowerMat (Aᵀ ⊗ₖ B) n *ᵥ fullVec n J) =
      tensorPowerMat B n * (J * tensorPowerMat A n) := by
  ext y x : 1
  rw [RayForms.unpack,Matrix.of_apply,Matrix.mulVec,dotProduct,pair_words_sum,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [tensorPowerMat_apply,kroneckerMap_apply,transpose_apply,
    Finset.prod_mul_distrib,fullVec,Function.comp_def]
  ring

theorem full_trace (A : Sq D) (B : Sq E) (n : ℕ) (J : Matrix (Fin n → E) (Fin n → D) ℂ) :
    star (fullVec n J) ⬝ᵥ (tensorPowerMat (Aᵀ ⊗ₖ B) n *ᵥ fullVec n J) =
      (J * tensorPowerMat A n * Jᴴ * tensorPowerMat B n).trace := by
  rw [unpack_dot,full_kernel,full_unpack,Matrix.mul_assoc,Matrix.trace_mul_comm]

theorem full_pair [DecidableEq D] [DecidableEq E] (u v : D → ℂ) (n : ℕ)
    (J : Matrix (Fin n → E) (Fin n → D) ℂ) :
    star (fullVec n J) ⬝ᵥ
        (tensorPowerMat (vecMulVec (star u) v ⊗ₖ (1 : Sq E)) n *ᵥ fullVec n J) =
      star ((J * symColumn D n) *ᵥ pureCoord n u) ⬝ᵥ
        ((J * symColumn D n) *ᵥ pureCoord n v) := by
  have t : vecMulVec (star u) v = (vecMulVec v (star u))ᵀ := by
    ext i j : 1
    exact mul_comm _ _
  have w : tensorPowerMat (vecMulVec v (star u)) n =
      vecMulVec (fun x : Fin n → D => ∏ i, v (x i))
        (star (fun x : Fin n → D => ∏ i, u (x i))) := by
    ext x y : 1
    simp only [tensorPowerMat_apply,vecMulVec_apply,Pi.star_apply,
      Finset.prod_mul_distrib,star_prod]
  rw [t,full_trace,tensorPowerMat_one,Matrix.mul_one,w,Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul,trace_vecMulVec,dotProduct_comm,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,pure_expand,pure_expand,star_mulVec]

end TargetForms
#print axioms TargetForms.fullVec
#print axioms TargetForms.full_unpack
#print axioms TargetForms.full_surjective
#print axioms TargetForms.full_kernel
#print axioms TargetForms.full_trace
#print axioms TargetForms.full_pair