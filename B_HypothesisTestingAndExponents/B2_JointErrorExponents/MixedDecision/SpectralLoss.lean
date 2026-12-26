import SpectralColumns

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {I H A : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]


variable {X : I → Mat H} (hx : ∀ i, IsQuantumState (X i)) (w : I → ℝ)

def rowBasis (i : I) := (hx i).1.isHermitian.eigenvectorUnitary.val

def rowLevels (i : I) (a : H) := w i * (hx i).1.isHermitian.eigenvalues a

set_option maxRecDepth 5000 in
omit [Fintype I] [LinearOrder I] in
theorem basis_normal (i : I) : (rowBasis hx i)ᴴ * rowBasis hx i = 1 := by
  let U := (hx i).1.isHermitian.eigenvectorUnitary
  change U.valᴴ * U.val = 1
  exact U.property.1

omit [Fintype I] [LinearOrder I] in
theorem weighted_spectrum (i : I) : (w i : ℂ) • X i =
    rowBasis hx i * diagonal (fun a => (rowLevels hx w i a : ℂ)) * (rowBasis hx i)ᴴ := by
  have h : X i = rowBasis hx i *
      diagonal (fun a => ((hx i).1.isHermitian.eigenvalues a : ℂ)) * (rowBasis hx i)ᴴ :=
    (hx i).1.isHermitian.spectral_theorem
  conv => lhs; rw [h]
  rw [← Matrix.smul_mul,← Matrix.mul_smul]
  congr 2
  ext a b
  by_cases e : a = b <;> simp [rowLevels,e]

theorem spectral_retains (hw : ∀ i, 0 ≤ w i) {t : ℝ} (ht : 0 < t) :
    Retains X w (sourceColumns (rowBasis hx) (rowLevels hx w) t)
      (sourceGroup (rowLevels hx w) t) (sourceMass (rowLevels hx w) t)
      (removed (rowBasis hx) (rowLevels hx w) t) := by
  refine ⟨hx,hw,source_grouped (basis_normal hx) _ _,fun a => ht.trans_le a.property,
    removed_positive _ (fun i a => mul_nonneg (hw i) ((hx i).1.eigenvalues_nonneg a)) _,
    fun i => ?_⟩
  rw [threshold_part,weighted_spectrum hx w,level_split]

omit [Fintype I] [LinearOrder I] in
theorem zero_excluded {t : ℝ} (ht : 0 < t) (i : I) (hi : w i = 0)
    (a : Above (rowLevels hx w) t) : sourceGroup (rowLevels hx w) t a ≠ i := by
  intro h
  have he := a.property
  change a.val.1 = i at h
  simp [rowLevels,h,hi,not_le.mpr ht] at he

end MultipleDecisions
