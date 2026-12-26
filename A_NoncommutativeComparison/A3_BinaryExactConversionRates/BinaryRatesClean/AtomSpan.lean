import LayerAtom
import FrameDiscretize

noncomputable section
namespace NearForms
open Matrix QCert QuantumCommon BlockDiagMemory JointGrid CongruentForms RayForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

variable {D : Type} [Fintype D] [DecidableEq D]

theorem sym_outer (x y : D → ℂ) (n : ℕ) :
    symAct (vecMulVec x (star y)) n = vecMulVec (pureCoord n x) (star (pureCoord n y)) := by
  have e : tensorPowerMat (vecMulVec x (star y)) n =
      vecMulVec (fun w : Fin n → D => ∏ j, x (w j))
        (star (fun w : Fin n → D => ∏ j, y (w j))) := by
    ext u v : 1
    simp only [tensorPowerMat_apply,vecMulVec_apply,Pi.star_apply,
      Finset.prod_mul_distrib,star_prod]
  have r (v : (Fin n → D) → ℂ) :
      star v ᵥ* symColumn D n = star ((symColumn D n)ᴴ *ᵥ v) := by
    rw [Matrix.star_mulVec,conjTranspose_conjTranspose]
  rw [symAct_tensor,e,← pure_expand x n,← pure_expand y n,Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul,r,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,sym_iso,
    Matrix.one_mulVec,Matrix.one_mulVec]

theorem sym_frame (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (t : J → ℂ) (x : J → D → ℂ),
      (∑ i, t i • RayForms.effect (pureCoord n (x i))) = 1 := by
  rcases isEmpty_or_nonempty D with empty|ne
  · refine ⟨Unit,inferInstance,fun _ => 1,fun _ => 0,?_⟩
    have eq : RayForms.effect (0 : D → ℂ) = (1 : Sq D) := by
      ext i
      exact isEmptyElim i
    simp only [Fintype.sum_unique,one_smul,← sym_pure,eq,symAct_one]
  obtain ⟨J,f,t,x,_,_,eq,_⟩ := finite_frame D n
  refine ⟨J,f,fun i => (t i : ℂ),x,?_⟩
  simpa only [Complex.coe_smul] using eq

theorem sym_ext (n : ℕ) (f g : Sq ↥(typeSet D n) →ₗ[ℂ] ℂ)
    (h : ∀ A : Sq D, f (symAct A n) = g (symAct A n)) : f = g := by
  obtain ⟨J,fj,t,x,e⟩ := sym_frame D n
  have pair (i j : J) := h (vecMulVec (x i) (star (x j)))
  apply LinearMap.ext
  intro B
  have eq : (∑ i, t i • RayForms.effect (pureCoord n (x i))) * B *
      (∑ i, t i • RayForms.effect (pureCoord n (x i))) = B := by
    rw [e,Matrix.one_mul,Matrix.mul_one]
  rw [← eq]
  simp only [Matrix.sum_mul,Matrix.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.smul_mul,Matrix.mul_smul,map_smul,RayForms.effect]
  rw [vecMulVec_mul,vecMulVec_mul_vecMulVec,vecMulVec_smul,← sym_outer,map_smul,map_smul,pair]

end NearForms
#print axioms NearForms.sym_outer
#print axioms NearForms.sym_frame
#print axioms NearForms.sym_ext