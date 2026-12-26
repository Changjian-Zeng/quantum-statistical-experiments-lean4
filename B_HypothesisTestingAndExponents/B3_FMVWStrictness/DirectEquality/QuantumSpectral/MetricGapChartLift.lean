import QuantumSpectral.MetricGapChart

/-! One affine factor for the entire column ball with a prescribed null center. -/
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {P W Z D : Space (m+1)}

private theorem chart_factor (hm : 0 < m) (hp : Corner P) (hw : W ∈ columnBall P) :
    ∃ D : Space (m+1), Dᴴ = D ∧ P*D = 0 ∧ D*P = 0 ∧
      D*D = slope m • (1-P) - (slope m)^2 • (W*Wᴴ) := by
  let k := slope m
  let R := k • (1-P) - k^2 • (W*Wᴴ)
  have lo : 0 < k := slope_pos hm
  have hi : k ≤ 1/4 := slope_le_quarter hm
  have r : R.PosSemidef := by
    have hr := (hp.compl.smul (show 0 ≤ k - k^2 by nlinarith)).add
      ((Matrix.le_iff.mp hw.2.2).smul (sq_nonneg k))
    convert hr using 1
    unfold R
    module
  let D := CFC.sqrt R
  have ds : Dᴴ = D := (CFC.sqrt_nonneg R).posSemidef.isHermitian
  have dr : D*D = R := CFC.sqrt_mul_sqrt_self _ r.nonneg
  have pr : P * R = 0 := by
    unfold R
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one,
      hp.idem,sub_self,← Matrix.mul_assoc,hw.1,Matrix.zero_mul,smul_zero,smul_zero,sub_zero]
  have pd : P * D = 0 := by
    apply self_mul_conjTranspose_eq_zero.mp
    rw [conjTranspose_mul,ds,hp.star,← Matrix.mul_assoc, Matrix.mul_assoc P D D, dr,pr,
      Matrix.zero_mul]
  have dp := congrArg conjTranspose pd
  rw [conjTranspose_mul,ds,hp.star,conjTranspose_zero] at dp
  exact ⟨D,ds,pd,dp,dr⟩

private theorem chart_product (hp : Corner P) (hz : Z ∈ columnBall P) (ds : Dᴴ = D)
    (pd : P*D = 0) (dp : D*P = 0) (k : ℝ) :
    let Y := (1/2 : ℝ) • P + k • Z + D
    Y * Yᴴ = (1/4 : ℝ) • P + (k/2) • (Z + Zᴴ) + k^2 • (Z*Zᴴ) + D*D := by
  have pz := congrArg conjTranspose hz.2.1
  rw [conjTranspose_mul,hp.star] at pz
  have zd : Z*D = 0 := by rw [← hz.2.1,Matrix.mul_assoc,pd,Matrix.mul_zero]
  have dz := congrArg conjTranspose zd
  rw [conjTranspose_mul,ds,conjTranspose_zero] at dz
  dsimp only
  simp only [conjTranspose_add,conjTranspose_smul,star_trivial,hp.star,ds,Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul,Matrix.mul_smul,hp.idem,pd,dp,pz,hz.2.1,zd,dz]
  module

theorem chart_lift (hm : 0 < m) (hp : Corner P) (hw : W ∈ columnBall P) :
    ∃ F : Space (m+1) → Space (m+1), MatrixPoly F ∧
      F W * (F W)ᴴ = (1/2:ℝ) • chartNull P W ∧ (P*F W).trace = (1/2:ℂ) ∧
      (1-P)*F W*P = slope m • W ∧ ∀ Z ∈ columnBall P, F Z * (F Z)ᴴ ≤ chartAlt P Z := by
  obtain ⟨D,ds,pd,dp,dd⟩ := chart_factor hm hp hw
  let k := slope m
  let F (Z : Space (m+1)) := (1/2 : ℝ) • P + k • Z + D
  have gram (Z) (hz : Z ∈ columnBall P) :
      F Z * (F Z)ᴴ = (1/4 : ℝ) • P + (k/2) • (Z + Zᴴ) + k^2 • (Z*Zᴴ) +
        (k • (1-P) - k^2 • (W*Wᴴ)) := by
    change F Z * (F Z)ᴴ = _ + (slope m • (1-P) - (slope m)^2 • (W*Wᴴ))
    rw [← dd]
    exact chart_product hp hz ds pd dp k
  refine ⟨F, ((MatrixPoly.const _).add (MatrixPoly.id.smul _)).add (MatrixPoly.const _),
    ?_,?_,?_,?_⟩
  · rw [gram W hw]
    unfold chartNull k
    module
  · simp only [F, Matrix.mul_add, Matrix.mul_smul,hp.idem,hw.1,pd,smul_zero,add_zero,
      trace_smul,hp.tr,Complex.real_smul]
    norm_num
  · simp only [F, Matrix.mul_add, Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,
      Matrix.sub_mul,Matrix.one_mul,hp.idem,hw.1,hw.2.1,dp,pd,sub_self,sub_zero,
      smul_zero,zero_add,add_zero]
    rfl
  · intro Z hz
    rw [gram Z hz]
    have lo : 0 < k := slope_pos hm
    have hi : k ≤ 1/4 := slope_le_quarter hm
    have pos := ((posSemidef_self_mul_conjTranspose W).smul (sq_nonneg k)).add
      ((hp.compl.smul (show 0 ≤ 2*k-k^2 by nlinarith)).add
        ((Matrix.le_iff.mp hz.2.2).smul (sq_nonneg k)))
    apply Matrix.le_iff.mpr
    convert pos using 1
    unfold chartAlt k
    module

end QuantumSpectral

#print axioms QuantumSpectral.chart_lift
