import QuantumSpectral.GroupsProjection

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {d m n : ℕ}

/-- Complex powers on the support, with the scalar zero extended by the
identically zero function, including at the imaginary axis. -/
def rayScalar (a : ℝ) (z : ℂ) : ℂ :=
  if 0 < a then Complex.exp ((Real.log a : ℂ) * z) else 0

def ray (A : Space d) (z : ℂ) : Space d :=
  open Classical in
  if h : A.IsHermitian then
    let U : Space d := h.eigenvectorUnitary
    U * diagonal (fun i => rayScalar (h.eigenvalues i) z) * Uᴴ
  else 0

theorem rayScalar_real (a s : ℝ) :
    rayScalar a (s:ℂ) = ((if 0 < a then a ^ s else 0 : ℝ) : ℂ) := by
  by_cases h : 0 < a
  · simp only [rayScalar,h,↓reduceIte,Real.rpow_def_of_pos h,Complex.ofReal_exp,Complex.ofReal_mul]
  · simp [rayScalar,h]

theorem rayScalar_mul_star (a : ℝ) (z : ℂ) :
    rayScalar a z * star (rayScalar a z) = rayScalar a ((2*z.re : ℝ) : ℂ) := by
  by_cases h : 0 < a
  · simp only [rayScalar,h,↓reduceIte,Complex.star_def]
    rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,← Complex.exp_add,
      ← mul_add,Complex.add_conj]
  · simp [rayScalar,h]

variable {A : Space d}

theorem ray_real (pa : A.PosSemidef) (s : ℝ) :
    ray A (s:ℂ) = matPosRpow A s := by
  simp only [ray,matPosRpow,pa.isHermitian,↓reduceDIte,rayScalar_real]

theorem ray_apply (pa : A.PosSemidef) (z : ℂ) (i j : Fin d) :
    ray A z i j = ∑ k, (pa.isHermitian.eigenvectorUnitary.val i k *
      rayScalar (pa.isHermitian.eigenvalues k) z) *
      star (pa.isHermitian.eigenvectorUnitary.val j k) := by
  simp only [ray,pa.isHermitian,↓reduceDIte]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply]

theorem ray_norm (pa : A.PosSemidef) (z : ℂ) :
    ray A z * (ray A z)ᴴ = matPosRpow A (2*z.re) := by
  rw [← ray_real pa]
  have hu : (pa.isHermitian.eigenvectorUnitary.val)ᴴ *
      pa.isHermitian.eigenvectorUnitary.val = 1 := pa.isHermitian.eigenvectorUnitary.property.1
  simp only [ray,pa.isHermitian,↓reduceDIte]
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    diagonal_conjTranspose,← Matrix.mul_assoc _ (diagonal _),group_conjugate hu]
  simp only [Pi.star_apply,rayScalar_mul_star]

theorem ray_norm_adj (pa : A.PosSemidef) (z : ℂ) :
    (ray A z)ᴴ * ray A z = matPosRpow A (2*z.re) := by
  rw [← ray_real pa]
  have hu : (pa.isHermitian.eigenvectorUnitary.val)ᴴ *
      pa.isHermitian.eigenvectorUnitary.val = 1 := pa.isHermitian.eigenvectorUnitary.property.1
  simp only [ray,pa.isHermitian,↓reduceDIte]
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    diagonal_conjTranspose,← Matrix.mul_assoc _ (diagonal _),group_conjugate hu]
  simp only [Pi.star_apply,mul_comm (star _),rayScalar_mul_star]

theorem ray_zero_le (pa : A.PosSemidef) : matPosRpow A 0 ≤ 1 := by
  change supportProj A ≤ 1
  have hH := isHermitian_one.sub (supportProj_isHermitian pa.isHermitian)
  have e : (1 - supportProj A) * (1 - supportProj A)ᴴ = 1 - supportProj A := by
    rw [hH.eq,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
      Matrix.mul_one,supportProj_idem pa.isHermitian,sub_self,sub_zero]
  exact Matrix.le_iff.mpr (e ▸ posSemidef_self_mul_conjTranspose (1-supportProj A))

end QuantumSpectral

#print axioms QuantumSpectral.rayScalar
#print axioms QuantumSpectral.ray
#print axioms QuantumSpectral.rayScalar_real
#print axioms QuantumSpectral.rayScalar_mul_star
#print axioms QuantumSpectral.ray_real
#print axioms QuantumSpectral.ray_apply
#print axioms QuantumSpectral.ray_norm
#print axioms QuantumSpectral.ray_norm_adj
#print axioms QuantumSpectral.ray_zero_le
