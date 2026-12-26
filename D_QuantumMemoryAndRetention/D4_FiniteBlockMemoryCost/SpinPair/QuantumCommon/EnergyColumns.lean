import QuantumCommon.WavePacketTest

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {G I J : Type}

def energyCols (U : Matrix G I ℂ) (e : J ↪ I) : Matrix G J ℂ := U.submatrix id e

theorem energy_gram [Fintype G] (U V : Matrix G I ℂ) (e f : J ↪ I) (i j : J) :
    ((energyCols U e)ᴴ * energyCols V f) i j = (Uᴴ * V) (e i) (f j) := rfl

theorem energy_isometry [Fintype G] [DecidableEq I] [DecidableEq J] (U : Matrix G I ℂ)
    (e : J ↪ I) (hu : Uᴴ * U = 1) : (energyCols U e)ᴴ * energyCols U e = 1 := by
  ext i j
  rw [energy_gram,hu,Matrix.one_apply,Matrix.one_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]

theorem energy_columns [Fintype I] [DecidableEq I] (U : Matrix G I ℂ) (p : I → ℝ) :
    U * diagonal (fun i => (p i:ℂ)) * Uᴴ =
      ∑ i, (p i:ℂ) • vecProj (fun x => U x i) := by
  ext x y
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecProj_apply,
    Matrix.mul_apply (M := U * _),Matrix.mul_diagonal,conjTranspose_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem energy_part [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (U : Matrix G I ℂ) (p : I → ℝ) (e : J ↪ I) (hp : ∀ i, 0 ≤ p i) :
    energyCols U e * diagonal (fun j => (p (e j):ℂ)) * (energyCols U e)ᴴ ≤
      U * diagonal (fun i => (p i:ℂ)) * Uᴴ := by
  classical
  rw [energy_columns (energyCols U e) (fun j => p (e j)),energy_columns]
  let f := fun i => (p i:ℂ) • vecProj (fun x => U x i)
  have he : ∑ j, f (e j) = ∑ i ∈ Finset.univ.image e, f i :=
    (Finset.sum_image e.injective.injOn).symm
  refine le_trans (le_of_eq he) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) ?_)
  intro i _ _
  exact ((vecProj_posSemidef (fun x => U x i)).smul
    (show 0 ≤ (p i:ℂ) by exact_mod_cast hp i)).nonneg

end QuantumCommon
