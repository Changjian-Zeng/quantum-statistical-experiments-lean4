import NcFloorTensor

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {D R : Type} {m : ℕ}

theorem floor_tensor_scale (A : Fin m → Sq D) (P : Sq R) (f : Fin m → ℝ) (t : ℝ) :
    FloorTensor (fun i => f i • A i) (t • P) = (t * ∏ i, f i) • FloorTensor A P := by
  ext x y
  simp only [Matrix.of_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_prod,prod_mul_distrib]
  ring

theorem floor_tensor_one [DecidableEq D] [DecidableEq R] (m : ℕ) :
    FloorTensor (fun _ : Fin m => (1:Sq D)) (1:Sq R) = 1 := by
  rw [floor_tensor_const,tensorPowerMat_one,one_kronecker_one]

theorem floor_const_mono {P A : Sq D} (hp : P.PosSemidef) {μ : ℝ}
    (hμ : 0 ≤ μ) (ho : μ • P ≤ A) (m : ℕ) (R : Type) [DecidableEq R] :
    μ^m • (tensorPowerMat P m ⊗ₖ (1:Sq R)) ≤ tensorPowerMat A m ⊗ₖ (1:Sq R) := by
  have h := floor_tensor_mono (A := fun _ : Fin m => μ • P) (B := fun _ => A)
    (fun _ => hp.smul hμ) (PosSemidef.one (n := R) (R := ℂ)) (fun _ => ho) le_rfl
  have h' := floor_tensor_scale (fun _ : Fin m => P) (1:Sq R) (fun _ => μ) 1
  rw [one_smul,one_mul,prod_const,card_univ,Fintype.card_fin] at h'
  rw [← floor_tensor_const,← floor_tensor_const]
  exact h'.symm.le.trans h

scoped notation "FloorSupport" => (fun (m : ℕ) (U Q R : Type)
    [Fintype Q] [DecidableEq U] [DecidableEq Q] [DecidableEq R] =>
  tensorPowerMat (FloorK U Q) m ⊗ₖ (1:Sq R))

variable (m : ℕ) (U Q R : Type) [Fintype U] [Fintype Q] [Fintype R]
    [DecidableEq U] [DecidableEq Q] [DecidableEq R]

omit [Fintype R] in
theorem floor_power_order [Nonempty U] {γ : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1/2) :
    (FloorMu (U ⊕ Q) γ)^m • FloorSupport m U Q R ≤ FloorChoi (FloorSuper m U Q R γ) := by
  obtain ⟨hp,ho⟩ := floor_order U Q hg hg'
  rw [floor_power]
  exact floor_const_mono (floor_k_psd U Q) hp.le ho m R

omit [Fintype R] [Fintype U] in
theorem floor_power_adj :
    (FloorSupport m U Q R)ᴴ = FloorSupport m U Q R := by
  rw [conjTranspose_kronecker,conjTranspose_one,tensorPowerMat_conjTranspose,floor_k_adj]

theorem floor_power_idem :
    FloorSupport m U Q R * FloorSupport m U Q R = FloorSupport m U Q R := by
  rw [← mul_kronecker_mul,Matrix.mul_one,tensorPowerMat_mul,floor_k_idem]

theorem floor_power_fixed (γ : ℝ) :
    FloorSupport m U Q R * FloorChoi (FloorSuper m U Q R γ) =
      FloorChoi (FloorSuper m U Q R γ) ∧
    FloorChoi (FloorSuper m U Q R γ) * FloorSupport m U Q R =
      FloorChoi (FloorSuper m U Q R γ) := by
  rw [floor_power]
  constructor
  · rw [← mul_kronecker_mul,Matrix.mul_one,tensorPowerMat_mul,floor_k_choi]
  rw [← mul_kronecker_mul,Matrix.mul_one,tensorPowerMat_mul,floor_choi_k]

end NoncommutingTargetRates
