import RayBase

noncomputable section
namespace RayForms
open Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 750000

variable {D E : Type} {n : ℕ}

def unpack (j : (Fin n → D × E) → ℂ) : Matrix (Fin n → E) (Fin n → D) ℂ :=
  Matrix.of fun y x => j (fun i => (x i,y i))

def pairWords (D E : Type) (n : ℕ) : ((Fin n → E) × (Fin n → D)) ≃ (Fin n → D × E) where
  toFun a i := (a.2 i,a.1 i)
  invFun w := (Prod.snd ∘ w,Prod.fst ∘ w)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype D] [Fintype E]

theorem pair_words_sum (f : (Fin n → D × E) → ℂ) :
    (∑ w, f w) = ∑ y : Fin n → E, ∑ x : Fin n → D, f (fun i => (x i,y i)) := by
  rw [← (pairWords D E n).sum_comp f,Fintype.sum_prod_type]
  rfl

theorem unpack_dot (j k : (Fin n → D × E) → ℂ) :
    star j ⬝ᵥ k = (unpack k * (unpack j)ᴴ).trace := by
  rw [dotProduct,pair_words_sum,Matrix.trace]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

theorem unpack_kernel {A : Sq D} (ha : A.PosDef) (B : Sq E) (j : (Fin n → D × E) → ℂ) :
    unpack (tensorPowerMat ((A.map star) ⊗ₖ B) n *ᵥ j) =
      tensorPowerMat B n * (unpack j * tensorPowerMat A n) := by
  have e (a b : D) : star (A a b) = A b a := by
    exact congrArg (fun C : Sq D => C b a) ha.isHermitian.eq
  ext y x : 1
  rw [unpack,Matrix.of_apply,Matrix.mulVec,dotProduct,pair_words_sum,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [tensorPowerMat_apply,kroneckerMap_apply,Matrix.map_apply,e,
    Finset.prod_mul_distrib,unpack,Matrix.of_apply]
  ring

theorem unpack_trace {A : Sq D} (ha : A.PosDef) (B : Sq E) (j : (Fin n → D × E) → ℂ) :
    (star j ⬝ᵥ (tensorPowerMat ((A.map star) ⊗ₖ B) n *ᵥ j)).re =
      (tensorPowerMat B n * (unpack j * tensorPowerMat A n * (unpack j)ᴴ)).trace.re := by
  rw [unpack_dot,unpack_kernel ha,Matrix.mul_assoc]

theorem unpack_pair (x : D → ℂ) (y : E → ℂ) (j : (Fin n → D × E) → ℂ) :
    ‖star j ⬝ᵥ (fun w => ∏ i, (star (x (w i).1) * y (w i).2))‖^2 =
      ‖star (fun z : Fin n → E => ∏ i, y (z i)) ⬝ᵥ
        (unpack j *ᵥ (fun u => ∏ i, x (u i)))‖^2 := by
  have e : star j ⬝ᵥ (fun w => ∏ i, (star (x (w i).1) * y (w i).2)) =
      star (star (fun z : Fin n → E => ∏ i, y (z i)) ⬝ᵥ
        (unpack j *ᵥ (fun u => ∏ i, x (u i)))) := by
    rw [dotProduct,pair_words_sum,dotProduct,Complex.star_def,map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mulVec,dotProduct,Finset.mul_sum,map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Pi.star_apply,unpack,Matrix.of_apply,Finset.prod_mul_distrib,
      Complex.star_def,map_mul,map_prod,starRingEnd_self_apply]
    ring
  rw [e,norm_star]

end RayForms
#print axioms RayForms.unpack
#print axioms RayForms.pairWords
#print axioms RayForms.pair_words_sum
#print axioms RayForms.unpack_dot
#print axioms RayForms.unpack_kernel
#print axioms RayForms.unpack_trace
#print axioms RayForms.unpack_pair
