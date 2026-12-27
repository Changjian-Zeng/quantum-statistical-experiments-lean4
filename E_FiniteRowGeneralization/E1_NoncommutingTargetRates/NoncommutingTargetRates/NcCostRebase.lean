import NcCostBasis

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert

variable {m : ℕ} {D I O U : Type} [Fintype U] [DecidableEq U] [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] {M : ℝ}

omit [DecidableEq D] [DecidableEq U] [Fintype U] in
theorem rebase_add (V : Matrix D U ℂ) (F G : Sq (D × D)) :
    (BasisGrid V)ᴴ * (F + G) * BasisGrid V =
      (BasisGrid V)ᴴ * F * BasisGrid V + (BasisGrid V)ᴴ * G * BasisGrid V := by
  rw [Matrix.mul_add,Matrix.add_mul]

omit [DecidableEq D] [DecidableEq U] [Fintype U] in
theorem rebase_smul (V : Matrix D U ℂ) (z : ℂ) (F : Sq (D × D)) :
    (BasisGrid V)ᴴ * (z • F) * BasisGrid V =
      z • ((BasisGrid V)ᴴ * F * BasisGrid V) := by
  rw [Matrix.mul_smul,Matrix.smul_mul]

scoped notation "RebaseSlot" => (fun {D U : Type} [Fintype D] (V : Matrix D U ℂ) =>
  (LinearMap.mk (AddHom.mk (fun F => (BasisGrid V)ᴴ * F * BasisGrid V)
    (rebase_add V)) (rebase_smul V) : Sq (D × D) →ₗ[ℂ] Sq (U × U)))

omit [DecidableEq D] [DecidableEq U] in
theorem rebase_apply (V : Matrix D U ℂ) (F : Sq (D × D)) (A : Sq U) :
    GridMap (RebaseSlot V F) A = Vᴴ * GridMap F (V * A * Vᴴ) * V := by
  have he : BasisGrid Vᴴ *ᵥ F *ᵥ BasisGrid V *ᵥ (fun i => A i.1 i.2) =
      (fun x => (Vᴴ * GridMap F (V * A * Vᴴ) * V) x.1 x.2) := by
    rw [basis_grid_vec]
    have hh := basis_grid_vec Vᴴ (GridMap F (V * A * Vᴴ))
    rw [conjTranspose_conjTranspose] at hh
    exact hh
  rw [← basis_grid_adj,mulVec_mulVec,mulVec_mulVec] at he
  ext i j
  exact congrFun he (i,j)

omit [Fintype U] in
theorem rebase_one (V : Matrix D U ℂ) (hv : Vᴴ * V = 1) : RebaseSlot V 1 = 1 := by
  change (BasisGrid V)ᴴ * (1 : Sq (D × D)) * BasisGrid V = 1
  rw [Matrix.mul_one,basis_grid_iso V hv]

omit [Fintype U] in
theorem rebase_unit (V : Matrix D U ℂ) (hv : Vᴴ * V = 1) (a b : D × D) (i j : U × U) :
    ‖RebaseSlot V (Matrix.single a b 1) i j‖ ≤ 1 := by
  let K := BasisGrid V
  have hk : Kᴴ * K = 1 := basis_grid_iso V hv
  change ‖(Kᴴ * Matrix.single a b (1:ℂ) * K) i j‖ ≤ 1
  rw [Matrix.mul_apply,sum_eq_single b]
  · rw [Matrix.mul_single_apply_same,mul_one,Matrix.conjTranspose_apply,norm_mul,norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _) (iso_entry K hk b j)).trans (iso_entry K hk a i)
  · intro x _ hx
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hx,zero_mul]
  · simp

theorem nu_rebase (V : Matrix D U ℂ) (hv : Vᴴ * V = 1) (h : 1 ≤ M)
    (A : Super m D I O) :
    Nu M (ExtendSlots (RebaseSlot V) A) ≤ Nu (DimCd (Fintype.card U)*M) A :=
  nu_extend h (RebaseSlot V) (rebase_one V hv)
    (fun a b i j => (rebase_unit V hv a b i j).trans (by norm_num)) A

end NoncommutingTargetRates
