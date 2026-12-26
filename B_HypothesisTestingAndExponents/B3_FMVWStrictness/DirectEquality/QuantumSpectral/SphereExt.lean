import QuantumSpectral.SpherePolar
import QuantumSpectral.SphereMove
import QuantumSpectral.ThickBall

/-! From a constant diagonal on the sphere to a scalar form on the word span. -/
namespace QuantumSpectral
open Matrix Set ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {m n : ℕ} {P : Mat (Fin (m^n) × Fin (m^n))} {c : ℝ}

private theorem sphere_scale (a : ℂ) (X : Space m) (n : ℕ) :
    matTensorPow (a • X) n = a^n • matTensorPow X n := by
  ext i j
  let e := tupleEquivPow m n
  have eq (Y : Space m) :
      matTensorPow Y n i j = ∏ t, Y (e i t) (e j t) := by
    simpa [e] using matTensorPow_apply_tuple Y n (e i) (e j)
  rw [Matrix.smul_apply, eq, eq]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private theorem sphere_vanish {Q : Mat (Fin (m^n) × Fin (m^n))}
    (h : ∀ A B : Space m,
      star (flat (matTensorPow A n)) ⬝ᵥ Q *ᵥ flat (matTensorPow B n) = 0)
    (X Y : Space (m^n)) (hx : X ∈ wordSpan (univ : Set (Space m)) n)
    (hy : Y ∈ wordSpan (univ : Set (Space m)) n) :
    star (flat X) ⬝ᵥ Q *ᵥ flat Y = 0 := by
  have f0 : flat (0 : Space (m^n)) = 0 := rfl
  unfold wordSpan at hx hy
  induction hx using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨A,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem Y hy =>
      obtain ⟨B,rfl⟩ := hy
      exact h A.val B.val
    | zero => rw [f0, mulVec_zero, dotProduct_zero]
    | add _ _ _ _ ha hb =>
      rw [flat_add, mulVec_add, dotProduct_add, ha, hb, add_zero]
    | smul a _ _ ha =>
      rw [flat_smul, mulVec_smul, dotProduct_smul, ha, smul_zero]
  | zero => rw [f0, star_zero, zero_dotProduct]
  | add _ _ _ _ ha hb =>
    rw [flat_add, star_add, add_dotProduct, ha, hb, add_zero]
  | smul a _ _ ha =>
    rw [flat_smul, star_smul, smul_dotProduct, ha, smul_zero]

open scoped Matrix.Norms.Frobenius in
theorem sphere_form (hp : P.PosSemidef)
    (hd : ∀ X : Space m, sq X = 1 →
      (star (flat (matTensorPow X n)) ⬝ᵥ P *ᵥ flat (matTensorPow X n)).re = c)
    (hn : 0 < n) (X Y : Space (m^n))
    (hx : X ∈ wordSpan (univ : Set (Space m)) n)
    (hy : Y ∈ wordSpan (univ : Set (Space m)) n) :
    star (flat X) ⬝ᵥ P *ᵥ flat Y = (c : ℂ) * (star (flat X) ⬝ᵥ flat Y) := by
  let Q := P - (c : ℂ) • 1
  have unit (A : Space m) (ha : sq A = 1) :
      star (flat (matTensorPow A n)) ⬝ᵥ Q *ᵥ flat (matTensorPow A n) = 0 := by
    have tr : (Aᴴ * A).trace = 1 := Complex.ext ha
      (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).trace_nonneg).2.symm
    unfold Q
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, flat_dot, sphere_word, tr, one_pow, mul_one, sub_eq_zero]
    exact Complex.ext (hd A ha)
      (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg _)).2.symm
  have all (A : Space m) :
      star (flat (matTensorPow A n)) ⬝ᵥ Q *ᵥ flat (matTensorPow A n) = 0 := by
    by_cases hz : A = 0
    · have h0 := sphere_scale 0 A n
      rw [zero_smul, zero_pow hn.ne', zero_smul] at h0
      rw [hz, h0, show flat (0 : Space (m^n)) = 0 from rfl, mulVec_zero, dotProduct_zero]
    let a := (‖A‖⁻¹ : ℝ)
    have na : a ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hz)
    have nor : sq ((a : ℂ) • A) = 1 := by
      rw [frobenius_square, norm_smul, Complex.norm_real, Real.norm_of_nonneg
        (show 0 ≤ a from inv_nonneg.mpr (norm_nonneg _))]
      unfold a
      rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), one_pow]
    have e := unit _ nor
    rw [sphere_scale, flat_smul, star_smul, mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul] at e
    have nz : (a : ℂ)^n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr na)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (star_ne_zero.mpr nz))).resolve_left nz
  have h := sphere_vanish (sphere_polar all) X Y hx hy
  unfold Q at h
  rwa [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_eq_zero] at h

end QuantumSpectral
