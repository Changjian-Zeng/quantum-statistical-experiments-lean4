import QuantumCommon.AtReturnRay

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000

variable {I : Type} [Fintype I] {Z : Fin 2 → Sq I} {t : ℝ}

theorem atReturn_pureE (x y : I → ℂ) (he : ‖star x ⬝ᵥ y‖ = t) :
    vecProj x * vecProj y * vecProj x = ((t^2:ℝ):ℂ) • vecProj x := by
  have h : star y ⬝ᵥ x = star (star x ⬝ᵥ y) := by
    rw [star_dotProduct]
  unfold vecProj
  rw [vecMulVec_mul_vecMulVec,vecMulVec_smul,Matrix.smul_mul,
    vecMulVec_mul_vecMulVec,vecMulVec_smul,smul_smul,
    h,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,he]

/-- An explicit single tag for a pair of pure states. Phases of the input
    representatives are arbitrary. -/
theorem atReturn_pure (x : Fin 2 → I → ℂ) (hZ : ∀ i, Z i = vecProj (x i))
    (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) (ht : 0 < t)
    (he : ‖star (x 0) ⬝ᵥ x 1‖ = t) :
    AtAngleTags Z Z (fun i (_ : Unit) => Z i) (fun _ => Z 0)
      (fun _ _ => 1) (fun _ => t) := by
  have hp (i) : (Z i).IsHermitian := by rw [hZ]; exact vecProj_isHermitian _
  have hd (i) : Z i * Z i = Z i := by
    rw [hZ,vecProj,vecMulVec_mul_vecMulVec,hx,one_smul]
  have hn : Z 0 ≠ 0 := by
    intro h
    have hz : (Z 0).trace = 1 := by rw [hZ,vecProj,trace_vecMulVec,dotProduct_comm,hx]
    rw [h,trace_zero] at hz
    exact zero_ne_one hz
  have hh : Z 0 * Z 1 * Z 0 = ((t^2:ℝ):ℂ) • Z 0 := by
    rw [hZ,hZ 1]
    exact atReturn_pureE _ _ he
  refine ⟨hp,hd,hd,fun _ => ⟨hp 0,hd 0,hp 1,hd 1,hp 0,hd 0,hn,ht,?_⟩,
    fun _ _ => le_rfl,fun i _ => ?_,?_,fun _ _ => zero_lt_one,fun _ _ => ?_⟩
  · rw [hh,Matrix.smul_mul,hd]
  · rw [Complex.ofReal_one,one_smul,hd]
  · rw [Fintype.sum_unique,atAngleU,smul_inv_smul₀
      (show (t:ℂ) ≠ 0 by exact_mod_cast ht.ne')]
  · rw [Complex.ofReal_one,one_smul]

theorem atReturn_pureBlock (x : Fin 2 → I → ℂ) (hZ : ∀ i, Z i = vecProj (x i))
    (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) (ht : 0 < t)
    (he : ‖star (x 0) ⬝ᵥ x 1‖ = t) (n : ℕ) :
    AtAngleTags (fcBlock Z n) (fcBlock Z n) (fun i (_ : Unit) => fcBlock Z n i)
      (fun _ => fcBlock Z n 0) (fun _ _ => 1) (fun _ => t^n) := by
  refine atReturn_pure (fun i => wordVec (x i) n) ?_ ?_ (pow_pos ht n) ?_
  · intro i
    rw [fcBlock,hZ,binStart_word]
  · intro i
    rw [wordVec_dot,hx,one_pow]
  · rw [wordVec_dot,norm_pow,he]

end QuantumCommon
