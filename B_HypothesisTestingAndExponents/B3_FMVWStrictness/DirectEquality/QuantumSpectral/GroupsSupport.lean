import QuantumSpectral.TensorMomentBasic

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {d m n : ℕ}

variable {B M Q X : Space d}

theorem bare_singleton_iff (pb : B.PosSemidef) (pm : M.PosSemidef) :
    M ∈ bareRegion {B} ↔ M ≤ B := by
  constructor
  · intro dom
    apply (test_order pm pb).mpr
    intro T pt
    have trial : Trial d 1 (fun X => expectation X T) := by
      refine ⟨matTensorPow T 1,tensor_positive pt _,fun Z _ => ?_⟩
      change expectation Z T = _
      rw [expectation,expectation,← word_mul,matTensorPow_trace,pow_one]
    obtain ⟨⟨Z,hz⟩,le⟩ := dom.2 _ _ trial
    change Z = B at hz
    subst Z
    exact le
  · exact fun h => ⟨pm,fun _ _ hf => ⟨⟨B,rfl⟩,hf.order pm pb h⟩⟩

theorem annihilate_gram (h : Q * X * Xᴴ = 0) : Q * X = 0 := by
  apply self_mul_conjTranspose_eq_zero.mp
  rw [conjTranspose_mul,← Matrix.mul_assoc,h,Matrix.zero_mul]

theorem single_support_fixed (pb : B.PosSemidef)
    (dom : M ∈ bareRegion (flatStates d ∪ {B})) (ht : 1 < M.trace.re) :
    supportProj B * M = M := by
  have z : (1-supportProj B) * B = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,supportProj_mul_self_psd (moment_isPSD pb),sub_self]
  have e := single_support dom ht z
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at e
  exact e.symm

theorem single_recover (pb : B.PosSemidef)
    (dom : M ∈ bareRegion (flatStates d ∪ {B})) (ht : 1 < M.trace.re) (h : ℝ) :
    matPosRpow B (h/2) * tilt B M h * matPosRpow B (h/2) = M := by
  have l := single_support_fixed pb dom ht
  have r : M * supportProj B = M := by
    simpa only [conjTranspose_mul,(supportProj_isHermitian pb.isHermitian).eq,
      dom.1.isHermitian.eq] using congrArg Matrix.conjTranspose l
  unfold tilt
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,
    matPosRpow_mul_matPosRpow pb.isHermitian,Matrix.mul_assoc _ (matPosRpow B (-h/2)),
    matPosRpow_mul_matPosRpow pb.isHermitian,show h/2 + -h/2 = 0 by ring,
    show -h/2 + h/2 = 0 by ring]
  change supportProj B * M * supportProj B = M
  rw [l,r]

theorem single_recover_factor (pb : B.PosSemidef)
    (dom : X * Xᴴ ∈ bareRegion (flatStates d ∪ {B})) (ht : 1 < (X * Xᴴ).trace.re)
    (h : ℝ) : matPosRpow B (h/2) * (matPosRpow B (-h/2) * X) = X := by
  have t := single_support_fixed pb dom ht
  have e : (1 - supportProj B) * X * Xᴴ = 0 := by
    rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,t,sub_self]
  have l := annihilate_gram e
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at l
  rw [← Matrix.mul_assoc,matPosRpow_mul_matPosRpow pb.isHermitian,
    show h/2 + -h/2 = 0 by ring]
  exact l.symm

end QuantumSpectral

#print axioms QuantumSpectral.bare_singleton_iff
#print axioms QuantumSpectral.annihilate_gram
#print axioms QuantumSpectral.single_support_fixed
#print axioms QuantumSpectral.single_recover
#print axioms QuantumSpectral.single_recover_factor
