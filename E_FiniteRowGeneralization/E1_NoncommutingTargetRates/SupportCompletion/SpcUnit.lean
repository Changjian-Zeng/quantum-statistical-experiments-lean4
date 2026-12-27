import SpcPairs

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [Fintype D]

theorem unit_scale (x : D → ℂ) (hx : x ≠ 0) :
    ∃ t : ℂ, 0 < t ∧ star t = t ∧ star (t • x) ⬝ᵥ (t • x) = 1 := by
  let z := star x ⬝ᵥ x
  have hp : 0 < z := dotProduct_star_self_pos_iff.mpr hx
  obtain ⟨hr,hi⟩ := Complex.pos_iff.mp hp
  let t : ℂ := Real.sqrt z.re
  have ht : 0 < t := Complex.pos_iff.mpr ⟨Real.sqrt_pos.mpr hr,rfl⟩
  have hs : star t = t := by simp [t]
  have hq : z = t * t := by
    rw [← sq]
    dsimp [t]
    rw [← Complex.ofReal_pow, Real.sq_sqrt hr.le]
    exact Complex.ext rfl hi.symm
  refine ⟨t⁻¹,inv_pos.mpr ht,by rw [star_inv₀,hs],?_⟩
  rw [star_smul,star_inv₀,hs,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  change t⁻¹ * (t⁻¹ * z) = 1
  rw [hq,inv_mul_cancel_left₀ ht.ne',inv_mul_cancel₀ ht.ne']

theorem unit_overlap (x y : D → ℂ) (h : star x ⬝ᵥ y ≠ 0) :
    ∃ a b : D → ℂ, star a ⬝ᵥ a = 1 ∧ star b ⬝ᵥ b = 1 ∧ 0 < star a ⬝ᵥ b ∧
    (∀ P : Sq D, P *ᵥ x = x → P *ᵥ a = a) ∧
    (∀ P : Sq D, P *ᵥ y = y → P *ᵥ b = b) := by
  let z := star x ⬝ᵥ y
  have hz : 0 < star x ⬝ᵥ star z • y := by
    rw [dotProduct_smul,smul_eq_mul,mul_comm]
    change 0 < z * star z
    rw [Complex.star_def,Complex.mul_conj]
    exact Complex.pos_iff.mpr ⟨Complex.normSq_pos.mpr h,rfl⟩
  obtain ⟨t,ht,hs,hu⟩ := unit_scale x (by intro e; simp [e] at h)
  obtain ⟨s,hr,_,hv⟩ := unit_scale (star z • y) (by intro e; rw [e,dotProduct_zero] at hz; exact (lt_irrefl _) hz)
  refine ⟨_,_,hu,hv,?_,fun P e => ?_,fun P e => ?_⟩
  · rw [star_smul,hs,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    exact mul_pos ht (mul_pos hr hz)
  · rw [mulVec_smul,e]
  · rw [mulVec_smul,mulVec_smul,e]

end SupportCompletion
