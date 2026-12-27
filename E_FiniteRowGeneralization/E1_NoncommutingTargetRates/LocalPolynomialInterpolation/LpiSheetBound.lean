import LpiSheet
import LpiEffResult

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D T : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
    (V : T → Submodule ℂ (D → ℂ))

theorem sheet_support (W : Submodule ℂ (D → ℂ)) {u l : ℕ} (M : Sq (Fin u → D))
    (h : rareSpace (Ortho W) u l ≤
      LinearMap.ker (M - Tens u (Ortho W)*M).mulVecLin) :
    Tens u (Ortho W) * M * RareProj (Ortho W) u l = M * RareProj (Ortho W) u l ∧
    LinearMap.range (M * RareProj (Ortho W) u l).mulVecLin ≤ PowSpace u W ∧
    (rareSpace (Ortho W) u l).map M.mulVecLin ≤ PowSpace u W := by
  let E := rareSpace (Ortho W) u l
  let P := Tens u (Ortho W)
  have hr : LinearMap.range P.mulVecLin = PowSpace u W := by
    unfold P
    rw [tensor_range,(ortho_spec _).2.2]
  have hf : P * M * Ortho E = M * Ortho E := by
    apply Matrix.mulVec_injective
    funext x
    have hx : (Ortho E) *ᵥ x ∈ E :=
      (ortho_spec E).2.2.le (LinearMap.mem_range_self (Ortho E).mulVecLin x)
    have hz := LinearMap.mem_ker.mp (h hx)
    rw [Matrix.mulVecLin_apply,Matrix.sub_mulVec,sub_eq_zero] at hz
    rw [← Matrix.mulVec_mulVec]
    conv_rhs => rw [← Matrix.mulVec_mulVec]
    exact hz.symm
  refine ⟨hf,?_,?_⟩
  · change LinearMap.range (M * Ortho E).mulVecLin ≤ _
    rw [← hf,Matrix.mul_assoc,Matrix.mulVecLin_mul,← hr]
    exact LinearMap.range_comp_le_range _ _
  rintro _ ⟨x,hx,rfl⟩
  have hz := LinearMap.mem_ker.mp (h hx)
  rw [Matrix.mulVecLin_apply,Matrix.sub_mulVec,sub_eq_zero] at hz
  rw [← hr]
  exact ⟨M *ᵥ x,by rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec]; exact hz.symm⟩

theorem sheet_exponent (c : ℕ) (C : ℝ) (hC : 1 ≤ C) (l : ℕ) :
    ((c*(l+1):ℕ):ℝ) ≤ (C+c)*(l+1) ∧ C^(l+1) ≤ Real.exp ((C+c)*(l+1)) := by
  have h : 0 ≤ C := by linarith
  constructor
  · push_cast
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h) (by positivity)
  have he := pow_le_pow_left₀ h (show C ≤ Real.exp C by linarith [Real.add_one_le_exp C]) (l+1)
  rw [← Real.exp_nat_mul] at he
  apply he.trans
  rw [Real.exp_le_exp,mul_comm _ C]
  push_cast
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem sheet_perp (H : Sq D) (hh : H * H = H) (ha : Hᴴ = H) :
    (1-H)*(1-H)=1-H ∧ (1-H)ᴴ=1-H ∧ (1-H)*H=0 ∧ H*(1-H)=0 := by
  simp [Matrix.sub_mul,Matrix.mul_sub,hh,ha]

end LocalPolynomialInterpolation
