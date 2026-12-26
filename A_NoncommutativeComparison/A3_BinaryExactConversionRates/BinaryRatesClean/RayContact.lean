import RayBase

noncomputable section
namespace RayForms
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E]

omit [DecidableEq D] in
theorem contact_dot (x : D → ℂ) : star x ⬝ᵥ x = ((∑ i, ‖x i‖^2 : ℝ) : ℂ) := by
  rw [dotProduct,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply,mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

omit [DecidableEq D] in
theorem contact_gram (U : Matrix E D ℂ) (v : D → ℂ) :
    effect v * (Uᴴ * U) * effect v = (∑ i, ‖(U *ᵥ v) i‖^2 : ℝ) • effect v := by
  have e : effect v * (Uᴴ * U) * effect v = (U * effect v)ᴴ * (U * effect v) := by
    rw [conjTranspose_mul,(show (effect v)ᴴ = effect v from (vecProj_isHermitian v).eq)]
    simp only [Matrix.mul_assoc]
  rw [e,effect,Matrix.mul_vecMulVec,conjTranspose_vecMulVec,star_star,
    vecMulVec_mul_vecMulVec,contact_dot,vecMulVec_smul,Complex.coe_smul]

theorem contact_estimate {P G : Sq D} {C p t : ℝ} (ph : P.IsHermitian) (pp : P * P = P)
    (g : G.PosSemidef) (lo : G ≤ C • (1 : Sq D)) (pg : P * G * P = p • P) (ht : 0 ≤ t) :
    (t*C + (1-t)*(t*p)) • P ≤ (t*C) • (1 : Sq D) + (1-t) • G := by
  have a := g.conjTranspose_mul_mul_same (1 - t • P)
  have b := ((Matrix.le_iff.mp lo).conjTranspose_mul_mul_same (1 - P)).smul ht
  have e : (1 - t • P)ᴴ * G * (1 - t • P) +
      t • ((1 - P)ᴴ * (C • (1 : Sq D) - G) * (1 - P)) =
      (t*C) • (1 : Sq D) + (1-t) • G - (t*C + (1-t)*(t*p)) • P := by
    simp only [conjTranspose_sub,conjTranspose_one,conjTranspose_smul,star_trivial,ph.eq,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,pg,pp]
    module
  exact Matrix.le_iff.mpr (e ▸ a.add b)

theorem ray_contact (U : Matrix E D ℂ) {q p : ℝ} (hq : 0 ≤ q) (lt : q < p) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b*q < 1 ∧
      ∀ v : D → ℂ, (∑ i, ‖v i‖^2) = 1 → p ≤ ∑ i, ‖(U *ᵥ v) i‖^2 →
        effect v ≤ a • (1 : Sq D) + b • (Uᴴ * U) := by
  let C := (Uᴴ * U).trace.re
  have gp := Matrix.posSemidef_conjTranspose_mul_self U
  have cp : 0 ≤ C := (Complex.nonneg_iff.mp gp.trace_nonneg).1
  have g : Uᴴ * U ≤ C • (1 : Sq D) := by
    simpa only [C,Complex.coe_smul] using (loewnerLE_iff_le _ _).mp (psd_le_trace_re_smul_one gp)
  have pp : 0 < p := hq.trans_lt lt
  obtain ⟨t,ta,tb⟩ := exists_between (show q / p < 1 from (div_lt_one pp).mpr lt)
  have tp := (div_nonneg hq pp.le).trans_lt ta
  have l := (div_lt_iff₀ pp).mp ta
  have h1 := sub_pos.mpr tb
  let r := t*C + (1-t)*(t*p)
  have rp : 0 < r := add_pos_of_nonneg_of_pos (mul_nonneg tp.le cp)
    (mul_pos h1 (mul_pos tp pp))
  refine ⟨r⁻¹*(t*C),r⁻¹*(1-t),mul_nonneg (inv_pos.mpr rp).le (mul_nonneg tp.le cp),
    mul_nonneg (inv_pos.mpr rp).le h1.le,?_,?_⟩
  · rw [mul_assoc,← mul_add,inv_mul_lt_iff₀ rp,mul_one]
    exact add_lt_add_right (mul_lt_mul_of_pos_left l h1) _
  intro v hv vl
  have idp : effect v * effect v = effect v := by
    rw [effect,vecMulVec_mul_vecMulVec,contact_dot,hv,Complex.ofReal_one,one_smul]
  have ph : (effect v).IsHermitian := vecProj_isHermitian v
  have a := contact_estimate ph idp gp g (contact_gram U v) tp.le
  have pre : r • effect v ≤ (t*C) • (1 : Sq D) + (1-t) • (Uᴴ * U) :=
    le_trans (smul_le_smul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left vl tp.le) h1.le)) (atAngle_proj_pos ph idp).nonneg) a
  have b := smul_le_smul_of_nonneg_left pre (inv_pos.mpr rp).le
  rwa [smul_add,smul_smul,smul_smul,smul_smul,inv_mul_cancel₀ rp.ne',one_smul] at b

end RayForms
#print axioms RayForms.contact_dot
#print axioms RayForms.contact_gram
#print axioms RayForms.contact_estimate
#print axioms RayForms.ray_contact