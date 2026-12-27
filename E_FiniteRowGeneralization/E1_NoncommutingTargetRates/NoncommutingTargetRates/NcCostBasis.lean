import NcCostLift

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert

variable {m : ℕ} {D I O U : Type} [Fintype U] [DecidableEq U] [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] {M : ℝ}

open scoped Kronecker

omit [DecidableEq D] [Fintype U] in
theorem iso_entry (V : Matrix D U ℂ) (hv : Vᴴ * V = 1) (i : D) (a : U) :
    ‖V i a‖ ≤ 1 := by
  have hh := congrArg (fun X : Sq U => X a a) hv
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq] at hh
  have ht : (∑ j, ‖V j a‖^2) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one,← hh]
    refine sum_congr rfl fun j _ => ?_
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
    rfl
  have hu := single_le_sum (s := univ) (f := fun j => ‖V j a‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  nlinarith only [ht,hu]

scoped notation "BasisGrid" => (fun {D U : Type} (V : Matrix D U ℂ) =>
  Matrix.kroneckerMap (fun a b => a*b) V (Matrix.map V (starRingEnd ℂ)))

omit [DecidableEq D] [Fintype U] in
theorem basis_grid_iso (V : Matrix D U ℂ) (hv : Vᴴ * V = 1) :
    (BasisGrid V)ᴴ * BasisGrid V = 1 := by
  have hu : (V.map (starRingEnd ℂ))ᴴ * V.map (starRingEnd ℂ) = 1 := by
    rw [← Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl),← Matrix.map_mul,hv]
    ext i j
    simp [Matrix.one_apply]
  dsimp only
  rw [conjTranspose_kronecker,← mul_kronecker_mul,hv,hu,one_kronecker_one]

omit [DecidableEq D] [DecidableEq U] [Fintype U] in
theorem basis_grid_vec (V : Matrix U D ℂ) (A : Sq D) :
    BasisGrid V *ᵥ (fun i => A i.1 i.2) =
      (fun x => (V * A * Vᴴ) x.1 x.2) := by
  funext x
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,Matrix.map_apply,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Complex.star_def]; ring

omit [DecidableEq D] [Fintype D] [DecidableEq U] [Fintype U] in
theorem basis_grid_adj (V : Matrix D U ℂ) : (BasisGrid V)ᴴ = BasisGrid Vᴴ := by
  dsimp only
  rw [conjTranspose_kronecker,Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl)]

end NoncommutingTargetRates
