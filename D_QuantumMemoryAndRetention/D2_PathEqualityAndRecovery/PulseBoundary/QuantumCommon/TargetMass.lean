import QuantumCommon.TargetFrobenius
import QuantumCommon.TargetColumns

/-! Real squared entries in a restricted angular matrix. -/
noncomputable section
namespace QuantumCommon
open Matrix

def targetMass (c s : ℝ) (h : ℕ) (S T : Finset ℕ) : ℝ :=
  ∑ i : Fin (h+1), ∑ j : Fin (h+1),
    if i.val ∈ S ∧ j.val ∈ T then spinEntry c s h i.val j.val ^ 2 else 0

def targetMask (h : ℕ) (S : Finset ℕ) : Matrix (Fin (h+1)) (Fin (h+1)) ℂ :=
  diagonal fun i => if i.val ∈ S then 1 else 0

private theorem mask_square (h : ℕ) (S : Finset ℕ) :
    targetMask h S * targetMask h S = targetMask h S := by
  rw [targetMask, diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp

variable {F : Type} [Fintype F] {h : ℕ}
    (U V : Matrix F (Fin (h+1)) ℂ)

theorem target_cross_mass (S T : Finset ℕ) {c s : ℝ}
    (hUV : Uᴴ * V = spinMatrix c s h) :
    (∑ i, ∑ j, ‖((U * targetMask h S)ᴴ * (V * targetMask h T)) i j‖^2) =
      targetMass c s h S T := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUV,
    ← Matrix.mul_assoc, targetMass]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hs : (targetMask h S)ᴴ = targetMask h S := by
    ext k l
    by_cases hkl : k = l
    · subst l
      simp [targetMask, conjTranspose_apply]
    · simp [targetMask, conjTranspose_apply, hkl, Ne.symm hkl]
  rw [hs, targetMask, targetMask, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : i.val ∈ S <;> by_cases hj : j.val ∈ T <;>
    simp [hi, hj, spinMatrix, Complex.norm_real, Real.norm_eq_abs]

private theorem image_coordinates (S : Finset ℕ) (P : Matrix F F ℂ) (x : F → ℂ)
    (hu : Uᴴ * U = 1) (hx : (U * Uᴴ) *ᵥ x = x) (hp : P * U = U * targetMask h S) :
    ∃ z, (U * targetMask h S) *ᵥ z = P *ᵥ x ∧ waveNorm z = waveNorm (P *ᵥ x) := by
  let z := targetMask h S *ᵥ (Uᴴ *ᵥ x)
  have he : U *ᵥ z = P *ᵥ x := by
    unfold z
    rw [Matrix.mulVec_mulVec, ← hp, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, hx]
  refine ⟨z, ?_, ?_⟩
  · rw [← he, ← Matrix.mulVec_mulVec]
    unfold z
    rw [Matrix.mulVec_mulVec (Uᴴ *ᵥ x), mask_square]
  · rw [← he, target_isometry_norm U hu]

theorem target_mass_bound (S T : Finset ℕ) {c s L : ℝ}
    (P Q : Matrix F F ℂ) (x y : F → ℂ)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (huv : Uᴴ * V = spinMatrix c s h)
    (hx : (U * Uᴴ) *ᵥ x = x) (hy : (V * Vᴴ) *ᵥ y = y)
    (hp : P * U = U * targetMask h S) (hq : Q * V = V * targetMask h T)
    (hm : targetMass c s h S T ≤ L^2) (hl : 0 ≤ L) :
    waveReal (P *ᵥ x) (Q *ᵥ y) ≤ L * (waveNorm (P *ᵥ x) * waveNorm (Q *ᵥ y)) := by
  obtain ⟨u, he, hn⟩ := image_coordinates U S P x hu hx hp
  obtain ⟨v, hf, hk⟩ := image_coordinates V T Q y hv hy hq
  have ha := target_cross_bound _ _ u v hl ((target_cross_mass U V S T huv).le.trans hm)
  rwa [he, hf, hn, hk] at ha

end QuantumCommon
