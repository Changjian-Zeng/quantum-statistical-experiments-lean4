import NobBalNorm

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {T E F : Type} [Fintype T] [Fintype E] [DecidableEq E] [Fintype F]

omit [DecidableEq E] in
theorem bal_frame_sum (U : T → Matrix F E ℂ) (A : Sq E) :
    (∑ a, ∑ b, (U a)ᴴ * (U a * A * (U b)ᴴ) * U b) =
      (∑ a, (U a)ᴴ * U a) * A * (∑ b, (U b)ᴴ * U b) := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  rw [Finset.sum_comm]

theorem bal_frame [DecidableEq F] (U : T → Matrix F E ℂ) (D : Sq E) {θ η : ℝ}
    (hθ : 0 ≤ θ) (ht : θ ≤ 1/2)
    (hl : ((1-θ:ℝ):ℂ) • (1:Sq E) ≤ ∑ a, (U a)ᴴ * U a)
    (hu : ∑ a, (U a)ᴴ * U a ≤ 1) (hd : ‖D-1‖ ≤ η) :
    ∃ H : T → T → Sq F,
      (∀ a b, ‖H a b‖ ≤ 2*(θ+η)) ∧
      (∑ a, ∑ b, (U a)ᴴ * H a b * U b) = D - ∑ a, (U a)ᴴ * U a := by
  let M := ∑ a, (U a)ᴴ * U a
  obtain ⟨hA,hB,hC,hD⟩ := bal_inverse M hθ ht hl hu
  have hM : Mᴴ = M := by
    simp only [M,Matrix.conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose]
  have hi : (M⁻¹)ᴴ * M = 1 := by
    simpa only [conjTranspose_mul,hM,conjTranspose_one] using congrArg conjTranspose hB
  let V := fun a => U a * M⁻¹
  have he : ∑ a, (V a)ᴴ * V a = M⁻¹ := by
    simp only [V,conjTranspose_mul,← Matrix.mul_assoc]
    simp only [Matrix.mul_assoc (M⁻¹)ᴴ (U _)ᴴ (U _),← Matrix.sum_mul,← Matrix.mul_sum]
    change (M⁻¹)ᴴ * M * M⁻¹ = M⁻¹
    rw [hi,Matrix.one_mul]
  have hv (a : T) : ‖V a‖ ≤ √2 := by
    have p (i : T) := posSemidef_conjTranspose_mul_self (V i)
    have w := (Finset.single_le_sum (f := fun i => (V i)ᴴ * V i)
      (fun i _ => (p i).nonneg) (mem_univ a)).trans he.le
    have f := (CStarAlgebra.norm_le_iff_le_algebraMap _ (by norm_num : (0:ℝ) ≤ 2)
      (p a).nonneg).mpr (w.trans ((CStarAlgebra.norm_le_iff_le_algebraMap _
        (by norm_num : (0:ℝ) ≤ 2) ((p a).nonneg.trans w)).mp hC))
    rw [l2_opNorm_conjTranspose_mul_self] at f
    exact Real.le_sqrt_of_sq_le (by simpa only [sq] using f)
  have h : ‖D-M‖ ≤ θ+η := by
    simpa only [sub_add_sub_cancel,add_comm η θ] using
      (norm_add_le (D-1) (1-M)).trans (add_le_add hd hD)
  refine ⟨fun a b => V a * (D-M) * (V b)ᴴ,?_,?_⟩
  · intro a b
    have g : ‖V a * (D-M)‖ ≤ √2 * (θ+η) := (l2_opNorm_mul _ _).trans
      (mul_le_mul (hv a) h (norm_nonneg _) (Real.sqrt_nonneg _))
    have g' := (norm_nonneg _).trans g
    refine (l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    refine (mul_le_mul g (hv b) (norm_nonneg _) g').trans ?_
    rw [mul_right_comm,Real.mul_self_sqrt (by norm_num)]
  have hy (a b : T) :
      V a * (D-M) * (V b)ᴴ = U a * (M⁻¹ * (D-M) * (M⁻¹)ᴴ) * (U b)ᴴ := by
    simp only [V,conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [hy]
  rw [bal_frame_sum]
  change M * (M⁻¹ * (D-M) * (M⁻¹)ᴴ) * M = D-M
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hB,Matrix.one_mul,Matrix.mul_assoc,hi,Matrix.mul_one]

end NonorthogonalBalancing
