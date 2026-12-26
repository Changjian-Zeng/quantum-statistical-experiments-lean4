import QuantumCommon.GapMoment
import QuantumCommon.OrderLossBasis

/-! Coordinates on the output space of a branch, including the zero branch. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq F]

/-- Choose exactly as many coordinates as the dimension of the range.
Every faithful input then has faithful output in the same coordinates. -/
theorem gap_range_rank (K : Matrix E F ℂ) :
    ∃ b : ℕ, b ≤ K.rank ∧ ∃ (T : Matrix E (Fin b) ℂ) (R : Matrix (Fin b) F ℂ),
      Tᴴ * T = 1 ∧ K = T * R ∧ ∀ P : Matrix F F ℂ, P.PosDef → (R * P * Rᴴ).PosDef := by
  let S := LinearMap.range (Matrix.toEuclideanLin K)
  let b := Module.finrank ℂ S
  have hb : b = K.rank :=
    (K.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun E ℂ).toBasis
      (EuclideanSpace.basisFun F ℂ).toBasis).symm
  let B := stdOrthonormalBasis ℂ S
  let T : Matrix E (Fin b) ℂ := Matrix.of fun i j => (B j).val i
  have ht : Tᴴ * T = 1 := by
    ext i j
    rw [← inner_matrix_col_col, Matrix.one_apply]
    exact orthonormal_iff_ite.mp B.orthonormal i j
  have hz (j : Fin b) : ∃ z, K *ᵥ z = Tᵀ j := by
    obtain ⟨z, hz⟩ := (B j).property
    exact ⟨WithLp.ofLp z, congrArg WithLp.ofLp hz⟩
  choose Z hZ using hz
  let D : Matrix F (Fin b) ℂ := Matrix.of fun i j => Z j i
  have hd : K * D = T := by
    ext i j
    exact congrFun (hZ j) i
  have hs : LinearMap.range T.mulVecLin ≤ LinearMap.range K.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    exact ⟨D *ᵥ x, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hd]⟩
  have he : LinearMap.range T.mulVecLin = LinearMap.range K.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq hs
    change T.rank = K.rank
    apply le_antisymm (Submodule.finrank_mono hs)
    have hle := Matrix.rank_mul_le_right Tᴴ T
    rw [ht, Matrix.rank_one, Fintype.card_fin] at hle
    exact hb.ge.trans hle
  let R := Tᴴ * K
  have hr : R * D = 1 := by unfold R; rw [Matrix.mul_assoc, hd, ht]
  have hi : Function.Injective (Rᴴ).mulVec := by
    have hi' : Dᴴ * Rᴴ = 1 := by
      simpa only [conjTranspose_mul, conjTranspose_one] using congrArg Matrix.conjTranspose hr
    intro x y hxy
    simpa only [mulVec_mulVec, hi', one_mulVec] using congrArg (fun z => Dᴴ *ᵥ z) hxy
  refine ⟨b, hb.le, T, R, ht, ?_, ?_⟩
  · apply Matrix.ext_of_mulVec_single
    intro j
    obtain ⟨x, hx⟩ : K *ᵥ Pi.single j 1 ∈ LinearMap.range T.mulVecLin :=
      he.symm ▸ (show K *ᵥ Pi.single j 1 ∈ LinearMap.range K.mulVecLin from ⟨_, rfl⟩)
    rw [mulVecLin_apply] at hx
    unfold R
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hx, mulVec_mulVec _ Tᴴ T, ht, one_mulVec]
  · intro P hp
    simpa only [conjTranspose_conjTranspose] using hp.conjTranspose_mul_mul_same hi

/-- Factor a branch through its range without discarding a zero branch. -/
theorem gap_range (K : Matrix E F ℂ) :
    ∃ b : ℕ, ∃ (T : Matrix E (Fin b) ℂ) (R : Matrix (Fin b) F ℂ),
      Tᴴ * T = 1 ∧ K = T * R ∧ ∀ P : Matrix F F ℂ, P.PosDef → (R * P * Rᴴ).PosDef := by
  obtain ⟨b, _, h⟩ := gap_range_rank K
  exact ⟨b, h⟩

end QuantumCommon
