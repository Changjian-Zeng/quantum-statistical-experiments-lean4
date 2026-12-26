import BlockDiagMemory.Basic

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/- A linear section on the range extends to a generalized inverse even
   for singular G and zero-dimensional spaces. -/
private theorem innerInverse (G : Matrix κ κ ℂ) :
    ∃ V : Matrix κ κ ℂ, G * V * G = G := by
  let f := Matrix.toLin' G
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨v, hv⟩ := g.exists_extend
  refine ⟨Matrix.toLin'.symm v, Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  change f (v (f x)) = f x
  have he : v (f x) = g (f.rangeRestrict x) := LinearMap.congr_fun hv (f.rangeRestrict x)
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))

omit [DecidableEq ι] in
private theorem projected (W : Matrix ι κ ℂ) (V : Matrix κ κ ℂ)
    (hv : (Wᴴ * W) * V * (Wᴴ * W) = Wᴴ * W) :
    W * (V * Wᴴ) * W = W := by
  let J := V * Wᴴ * W - 1
  have h : Wᴴ * W * J = 0 := by
    dsimp [J]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc V,
      ← Matrix.mul_assoc (Wᴴ * W), hv, sub_self]
  have hz : W * J = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Jᴴ, ← Matrix.mul_assoc Wᴴ, h, Matrix.mul_zero]
  dsimp [J] at hz
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc W] at hz
  exact sub_eq_zero.mp hz

omit [DecidableEq ι] in
theorem orthogonalSection (W : Matrix ι κ ℂ) :
    ∃ K : Matrix κ ι ℂ, W * K * W = W ∧ (W * K)ᴴ * (W * K) = W * K := by
  obtain ⟨V, hv⟩ := innerInverse (Wᴴ * W)
  have hv' : (Wᴴ * W) * Vᴴ * (Wᴴ * W) = Wᴴ * W := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using congrArg Matrix.conjTranspose hv
  let K := V * Wᴴ
  have hk : (W * K)ᴴ * W = W := by
    dsimp [K]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc W Vᴴ]
    exact projected W Vᴴ hv'
  exact ⟨K, projected W V hv, by rw [← Matrix.mul_assoc, hk]⟩

end QuantumCommon
