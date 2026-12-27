import NobExLocal

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {T D : Type} [Fintype D] [DecidableEq D] [Fintype T] [Nonempty T]

theorem exclusion_gap (P : T → Sq D)
    (hs : ∀ i, (P i)ᴴ = P i) (hp : ∀ i, P i * P i = P i)
    (hz : ∀ x, (∀ i, P i *ᵥ x = x) → x = 0) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ μ • (1:Sq D) ≤ ExclusionMean P := by
  let R : Matrix (T × D) D ℂ := Matrix.of fun b j => (1-P b.1) b.2 j
  have hk : LinearMap.ker R.mulVecLin = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have he := LinearMap.mem_ker.mp hx
    apply hz
    intro i
    have hi : (1-P i) *ᵥ x = 0 := by
      funext j
      exact congrFun he (i,j)
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at hi
    exact hi.symm
  have he : Rᴴ * R = ∑ i, (1-P i) := by
    have eq (i : T) : (1-P i)ᴴ * (1-P i) = 1-P i := by
      rw [conjTranspose_sub,conjTranspose_one,hs,Matrix.sub_mul,Matrix.one_mul,
        Matrix.mul_sub,Matrix.mul_one,hp,sub_self,sub_zero]
    calc
      _ = ∑ i, (1-P i)ᴴ * (1-P i) := by
        ext x y
        simp only [R,Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,
          Matrix.of_apply,Matrix.sum_apply]
      _ = _ := Finset.sum_congr rfl fun i _ => eq i
  have htop : LinearMap.range (Rᴴ * R).mulVecLin = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    apply LinearMap.surjective_of_injective
    rw [← LinearMap.ker_eq_bot,Matrix.ker_mulVecLin_conjTranspose_mul_self,hk]
  have pn := posSemidef_conjTranspose_mul_self R
  obtain ⟨c,hc,hc'⟩ := calib_dominated (Matrix.PosSemidef.one (n := D)) pn (by rw [htop]; exact le_top)
  have ht : (0:ℝ) < Fintype.card T := by positivity
  let r := (Fintype.card T:ℝ)⁻¹ * (c+1)⁻¹
  have hr : 0 < r := by unfold r; positivity
  refine ⟨min r 1,lt_min hr one_pos,min_le_right _ _,?_⟩
  refine le_trans (smul_le_smul_of_nonneg_right (min_le_left _ _) zero_le_one) ?_
  rw [Complex.coe_smul] at hc'
  have hc'' := hc'.trans (smul_le_smul_of_nonneg_right (by linarith : c ≤ c+1) pn.nonneg)
  have hu := smul_le_smul_of_nonneg_left hc'' hr.le
  rw [smul_smul,show r * (c+1) = (Fintype.card T:ℝ)⁻¹ by
    unfold r; field_simp,he] at hu
  exact hu

end NonorthogonalBalancing
