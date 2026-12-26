import CompleteReturn

noncomputable section
namespace LieMemory
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem center_unitary {d : ℕ} (G H U : Space d)
    (hgh : G * H = 1) (hhg : H * G = 1)
    (hu : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (h : Hᴴ = U * G) :
    Gᴴ * G = 1 ∧ G * Gᴴ = 1 ∧ H = Gᴴ := by
  have uu : Uᴴ * U = 1 := (Unitary.mem_iff.mp hu).1
  have eq : H * Hᴴ = Gᴴ * G := by
    calc
      _ = (U * G)ᴴ * (U * G) := by rw [← h,conjTranspose_conjTranspose]
      _ = _ := by
        rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Gᴴ,uu,Matrix.mul_one]
  have sq : (Gᴴ * G) * (Gᴴ * G) = 1 := by
    calc
      _ = (Gᴴ * G) * (H * Hᴴ) := by rw [eq]
      _ = 1 := by
        rw [← Matrix.mul_assoc,Matrix.mul_assoc Gᴴ,hgh,Matrix.mul_one,
          ← conjTranspose_mul,hhg,conjTranspose_one]
  have pos := Matrix.nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self G)
  have unit : Gᴴ * G = 1 := by
    rw [← CFC.sqrt_mul_self (Gᴴ * G) pos,sq,CFC.sqrt_one]
  have inv : H = Gᴴ := by
    calc
      H = (Gᴴ * G) * H := by rw [unit,Matrix.one_mul]
      _ = Gᴴ := by rw [Matrix.mul_assoc,hgh,Matrix.mul_one]
  exact ⟨unit,by rw [← inv,hgh],inv⟩

theorem normalize_mirror {d : ℕ} (G H U X Y : Space d)
    (hgh : G * H = 1) (hhg : H * G = 1)
    (hu : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (h : Hᴴ = U * G)
    (hxy : Yᴴ = U * X) :
    (Y * G)ᴴ = H * X := by
  have inv := (center_unitary G H U hgh hhg hu h).2.2
  have idU : U = 1 := by
    calc
      U = (U * G) * H := by rw [Matrix.mul_assoc,hgh,Matrix.mul_one]
      _ = 1 := by rw [← h,inv,conjTranspose_conjTranspose,← inv,hgh]
  rw [conjTranspose_mul,hxy,idU,Matrix.one_mul,inv]

end LieMemory
