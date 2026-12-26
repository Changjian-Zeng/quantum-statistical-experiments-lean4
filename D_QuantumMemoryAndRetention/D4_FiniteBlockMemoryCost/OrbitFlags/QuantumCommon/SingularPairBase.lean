import QuantumCommon.CongruencePair

/-! Diagonalising two positive matrices whose sum is a projection.
If E = X + Y is a projection, H = E + X has exactly the same support.
Diagonalising H separates its nullspace from both positive rows. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I] {X Y : Sq I}

omit [DecidableEq I] in
private theorem first_zero {v : I → ℂ} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (h : (X + Y) *ᵥ v = 0) : X *ᵥ v = 0 := by
  apply hx.dotProduct_mulVec_zero_iff.mp
  have he : star v ⬝ᵥ (X *ᵥ v) + star v ⬝ᵥ (Y *ᵥ v) = 0 := by
    rw [← dotProduct_add, ← add_mulVec, h, dotProduct_zero]
  exact le_antisymm ((le_add_of_nonneg_right (hy.dotProduct_mulVec_nonneg v)).trans he.le)
    (hx.dotProduct_mulVec_nonneg v)

private theorem support_mul (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (he : (X+Y)*(X+Y) = X+Y) : (X+Y)*(X+Y+X) = X+Y+X := by
  let M := 1 - (X+Y)
  have hz : (X+Y)*M = 0 := by
    unfold M
    rw [Matrix.mul_sub, Matrix.mul_one, he, sub_self]
  have hm : X*M = 0 := by
    ext i j
    have h : (X+Y) *ᵥ (fun k => M k j) = 0 := funext fun k =>
      congrArg (fun N : Sq I => N k j) hz
    exact congrFun (first_zero hx hy h) i
  unfold M at hm
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hm
  have ht := congrArg Matrix.conjTranspose hm.symm
  rw [conjTranspose_mul, hx.1.eq, (hx.add hy).1.eq] at ht
  rw [Matrix.mul_add, he, ht]

omit [Fintype I] in
private theorem diag_psd {Z : Sq I} (hz : Z.PosSemidef)
    (h : ∀ i j, i ≠ j → Z i j = 0) :
    ∃ z : I → ℝ, (∀ i, 0 ≤ z i) ∧ Z = realDiag z := by
  refine ⟨fun i => (Z i i).re, fun i => (Complex.nonneg_iff.mp (hz.diag_nonneg (i := i))).1, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    rw [realDiag, diagonal_apply_eq]
    exact Complex.ext rfl (Complex.nonneg_iff.mp hz.diag_nonneg).2.symm
  · rw [h i j hij, realDiag, diagonal_apply_ne _ hij]

private theorem support_diagonal {d : I → ℝ} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (he : (X+Y)*(X+Y) = X+Y) (hd : X+Y+X = realDiag d)
    (i j : I) (hij : i ≠ j) : (X+Y) i j = 0 := by
  by_cases hj : (d j : ℂ) = 0
  · have hz : (X+Y+X) * (1 : Sq I) = realDiag d := by rw [Matrix.mul_one, hd]
    have hc : (X+Y+X) *ᵥ (fun k => (1 : Sq I) k j) = 0 := by
      funext k
      change ((X+Y+X) * (1 : Sq I)) k j = 0
      rw [hz,realDiag]
      by_cases h : k = j
      · subst k
        rwa [diagonal_apply_eq]
      · rw [diagonal_apply_ne _ h]
    have h := congrFun (first_zero (hx.add hy) hx hc) i
    change ((X+Y) * (1 : Sq I)) i j = 0 at h
    rwa [Matrix.mul_one] at h
  · have hm := support_mul hx hy he
    rw [hd] at hm
    have h := congrArg (fun Z : Sq I => Z i j) hm
    simp only [realDiag, mul_diagonal, diagonal_apply_ne _ hij] at h
    exact (mul_eq_zero.mp h).resolve_right hj

theorem projection_pair (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (he : (X+Y)*(X+Y) = X+Y) :
    ∃ (U : Sq I) (a b : I → ℝ), IsUnit U ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      X = U * realDiag a * Uᴴ ∧ Y = U * realDiag b * Uᴴ := by
  have hh := ((hx.add hy).add hx).1
  let U : Sq I := hh.eigenvectorUnitary
  have hu : IsUnit U := Unitary.isUnit_coe (U := hh.eigenvectorUnitary)
  have h₁ : Uᴴ * U = 1 := Unitary.coe_star_mul_self hh.eigenvectorUnitary
  have h₂ : U * Uᴴ = 1 := Unitary.coe_mul_star_self hh.eigenvectorUnitary
  let S := Uᴴ * X * U
  let T := Uᴴ * Y * U
  have hs : S.PosSemidef := hx.conjTranspose_mul_mul_same U
  have ht : T.PosSemidef := hy.conjTranspose_mul_mul_same U
  have est : S+T = Uᴴ*(X+Y)*U := by rw [Matrix.mul_add,Matrix.add_mul]
  have ee : (S+T)*(S+T) = S+T := by
    rw [est]
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ U Uᴴ, h₂, Matrix.mul_one,
      Matrix.mul_assoc Uᴴ (X+Y) (X+Y), he]
  let d := hh.eigenvalues
  have ed : S+T+S = realDiag d := by
    have hu' : X+Y+X = U * realDiag d * Uᴴ := spec_eq hh
    rw [est, show S = Uᴴ * X * U from rfl, ← Matrix.add_mul, ← Matrix.mul_add, hu']
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ U, h₁, Matrix.one_mul, Matrix.mul_one]
  have hst := support_diagonal hs ht ee ed
  have ds (i j : I) (hij : i ≠ j) : S i j = 0 := by
    have h := congrArg (fun Z : Sq I => Z i j) ed
    simpa only [Matrix.add_apply, show S i j + T i j = 0 from hst i j hij,
      zero_add, realDiag, diagonal_apply_ne _ hij] using h
  obtain ⟨a,ha,ea⟩ := diag_psd hs ds
  obtain ⟨b,hb,eb⟩ := diag_psd ht (fun i j hij => by
    simpa only [Matrix.add_apply, ds i j hij, zero_add] using hst i j hij)
  refine ⟨U,a,b,hu,ha,hb,?_,?_⟩
  · rw [← ea]
    unfold S
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h₂, Matrix.one_mul, Matrix.mul_assoc, h₂, Matrix.mul_one]
  · rw [← eb]
    unfold T
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h₂, Matrix.one_mul, Matrix.mul_assoc, h₂, Matrix.mul_one]

end QuantumCommon
