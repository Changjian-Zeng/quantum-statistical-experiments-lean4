import BlockDiagMemory.Basic

namespace QuantumErasure
open Matrix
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
private theorem orthogonalSection (W : Matrix ι κ ℂ) :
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

omit [DecidableEq ι] in
private theorem compress (W : Matrix ι κ ℂ) (K : Matrix κ ι ℂ) (hk : W * K * W = W)
    (D H : Matrix κ κ ℂ) (hD : D.PosSemidef) (hH : H.PosSemidef)
    (hs : D + H = Wᴴ * W) :
    Wᴴ * (Kᴴ * D * K) * W = D := by
  let J := K * W - 1
  have hj : W * J = 0 := by
    dsimp [J]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hk, sub_self]
  have hj' : Jᴴ * D * J + Jᴴ * H * J = 0 := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, hs, Matrix.mul_assoc, Matrix.mul_assoc, hj,
      Matrix.mul_zero, Matrix.mul_zero]
  have hdz : Jᴴ * D * J = 0 :=
    le_antisymm ((le_add_of_nonneg_right (hH.conjTranspose_mul_mul_same J).nonneg).trans
      hj'.le) (hD.conjTranspose_mul_mul_same J).nonneg
  have he : D * J = 0 := by
    obtain ⟨A, ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.nonneg
    rw [Matrix.star_eq_conjTranspose] at ha
    have haj : A * J = 0 := by
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Jᴴ, ← Matrix.mul_assoc Aᴴ, ← ha,
        ← Matrix.mul_assoc, hdz]
    rw [ha, Matrix.mul_assoc, haj, Matrix.mul_zero]
  have ht : D * (K * W) = D := by
    dsimp [J] at he
    rw [Matrix.mul_sub, Matrix.mul_one] at he
    exact sub_eq_zero.mp he
  have ht' : (K * W)ᴴ * D = D := by
    simpa only [Matrix.conjTranspose_mul, hD.isHermitian.eq] using congrArg Matrix.conjTranspose ht
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
    Matrix.mul_assoc _ D, Matrix.mul_assoc _ _ W, Matrix.mul_assoc D, ht, ht']

/-- Every three-term positive decomposition of a Gram matrix lifts to
    a POVM on the original space. The unused orthogonal complement is
    assigned to the third effect. No rank or nonemptiness hypothesis. -/
theorem lift_three (W : Matrix ι κ ℂ) (D E F : Matrix κ κ ℂ) (hD : D.PosSemidef)
    (hE : E.PosSemidef) (hF : F.PosSemidef) (hs : D + E + F = Wᴴ * W) :
    ∃ P Q R : Matrix ι ι ℂ, P.PosSemidef ∧ Q.PosSemidef ∧ R.PosSemidef ∧
      P + Q + R = 1 ∧ Wᴴ * P * W = D ∧ Wᴴ * Q * W = E ∧ Wᴴ * R * W = F := by
  obtain ⟨K, hk, hproj⟩ := orthogonalSection W
  have hres : (1 - W * K).PosSemidef := by
    have hp : (1 - W * K)ᴴ * (1 - W * K) = 1 - W * K := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.mul_sub, Matrix.mul_one,
        Matrix.sub_mul, Matrix.one_mul, hproj, sub_self, sub_zero]
      have hh := congrArg Matrix.conjTranspose hproj
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hproj] at hh
      rw [← hh]
    exact hp ▸ Matrix.posSemidef_conjTranspose_mul_self (1 - W * K)
  refine ⟨Kᴴ * D * K, Kᴴ * E * K, Kᴴ * F * K + (1 - W * K),
    hD.conjTranspose_mul_mul_same K, hE.conjTranspose_mul_mul_same K,
    (hF.conjTranspose_mul_mul_same K).add hres, ?_, ?_, ?_, ?_⟩
  · rw [← add_assoc, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.mul_add,
      hs, Matrix.mul_assoc Kᴴ, Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc Kᴴ,
      ← Matrix.conjTranspose_mul, hproj, add_sub_cancel]
  · exact compress W K hk D (E + F) hD (hE.add hF) (by rw [← add_assoc, hs])
  · exact compress W K hk E (D + F) hE (hD.add hF) (by rw [← add_assoc, add_comm E, hs])
  · have hz : (1 - W * K) * W = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hk, sub_self]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc Wᴴ (1 - W * K), hz, Matrix.mul_zero,
      add_zero]
    exact compress W K hk F (D + E) hF (hD.add hE) (by rw [add_comm F, hs])

end QuantumErasure
