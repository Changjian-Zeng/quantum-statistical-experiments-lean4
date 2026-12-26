import QuantumSpectral.FarThresholdFace

/-! A trace of a square is a holomorphic polynomial. On the given Hermitian
slice it coincides with the squared Hilbert–Schmidt norm. -/
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

theorem matrix_slice {D Z : Space m} {E : Set (Space m)}
    (ce : IsCompact E) (hz : Z ∈ hull E)
    (rg : ∀ Y ∈ E, (D * Y - D * Z).IsHermitian) :
    Z ∈ hull {Y ∈ E | D*Y = D*Z} := by
  let A (Y : Space m) := D * Y - D * Z
  let g (Y : Space m) := (A Y * A Y).trace
  have p (i j : Fin m) : Poly (fun Y => A Y i j) := by
    simp only [A,Matrix.sub_apply,Matrix.mul_apply]
    apply Poly.sub _ (Poly.const _)
    apply poly_sum
    intro k
    exact (Poly.const _).mul (Poly.entry k j)
  have pg : Poly g := by
    simp only [g,Matrix.trace,diag_apply,Matrix.mul_apply]
    apply poly_sum
    intro i
    apply poly_sum
    intro j
    exact (p i j).mul (p j i)
  have gz : g Z = 0 := by simp [g,A]
  have h (Y) (hy : Y ∈ E) : g Y = ((A Y)ᴴ * A Y).trace := by
    rw [show (A Y)ᴴ = A Y from rg Y hy]
  have r : ∀ Y ∈ E, (g Y).im = (g Z).im := by
    intro Y hy
    rw [gz,Complex.zero_im,h _ hy]
    exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (A Y)).trace_nonneg).2.symm
  intro f pf b hb
  apply hull_real_face ce hz pg r f pf b
  rintro Y ⟨hy,eq⟩
  rw [gz,h _ hy] at eq
  have z : sq (A Y) = 0 := by rw [sq,eq,Complex.zero_re]
  exact hb Y ⟨hy,sub_eq_zero.mp (eq_zero_of_sq _ z)⟩

end QuantumSpectral

#print axioms QuantumSpectral.matrix_slice
