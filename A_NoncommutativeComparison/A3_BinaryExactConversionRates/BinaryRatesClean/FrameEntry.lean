import SphereBase

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

variable [DecidableEq D] {m : ℕ}

theorem frame_entry (a b : Fin m → D) :
    (symColumn D m * (symColumn D m)ᴴ) a b =
      if wordType a = wordType b then (multiplicity m (wordType a) : ℂ)⁻¹ else 0 := by
  let t : ↥(typeSet D m) := ⟨wordType a,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single t]
  · rw [conjTranspose_apply]
    split_ifs with h
    · rw [← sym_eq h, mul_comm, sym_entry, ite_eq_left (show wordType a = t.val from rfl)]
    · have ne : wordType b ≠ t.val := Ne.symm h
      simp [symColumn, ne]
  · intro u _ ne
    have d : wordType a ≠ u.val := fun e => ne (Subtype.ext e.symm)
    simp [symColumn,d]
  · simp

theorem frame_factor (a b : Fin m → D) :
    (if wordType a = wordType b then (Real.pi : ℂ)^Fintype.card D *
      ∏ i, ((wordType a i).factorial : ℂ) else 0) =
      ((Real.pi : ℂ)^Fintype.card D * (m.factorial : ℂ)) *
        (symColumn D m * (symColumn D m)ᴴ) a b := by
  rw [frame_entry]
  split_ifs with h
  · have t : wordType a ∈ typeSet D m :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have f : (multiplicity m (wordType a) : ℂ) *
        (∏ i, ((wordType a i).factorial : ℂ)) = (m.factorial : ℂ) := by
      exact_mod_cast RayForms.multiplicity_factorial (D := D) (n := m) ⟨_,t⟩
    rw [← f,mul_assoc,mul_comm (CongruentForms.multiplicity m (wordType a) : ℂ),mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (multiplicity_pos t).ne'),mul_one]
  · simp

end SphereMoments
#print axioms SphereMoments.frame_entry
#print axioms SphereMoments.frame_factor
