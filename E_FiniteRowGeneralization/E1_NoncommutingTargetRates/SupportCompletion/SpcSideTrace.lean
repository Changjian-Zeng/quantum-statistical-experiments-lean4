import SpcSideAux

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {B J I T : Type} [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

theorem side_state_bound (M : CPMap I J) (X : Sq I) (hx : IsQuantumState X)
    {δ : ℝ} (hl : δ ≤ 1/2) (he : ‖1-M.krausSum‖ ≤ δ) :
    1 - (M.apply X).trace.re ≤ δ ∧ (M.apply X).trace.re ≤ 2 := by
  let F := M.krausSum
  have hf : IsSelfAdjoint F := IsSelfAdjoint.of_nonneg (branch_positive M).nonneg
  have h1 := IsSelfAdjoint.of_nonneg (show (0:Sq I) ≤ 1 from zero_le_one)
  have hu := reserve_trace X _ _ hx.1 (trim_distance_order (h1.sub hf) he)
  have hd := reserve_trace X _ _ hx.1
    (trim_distance_order (hf.sub h1) (show ‖F-1‖ ≤ δ by rwa [norm_sub_rev]))
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
    hx.2,Complex.sub_re,Complex.one_re,Complex.real_smul,mul_one,
    Complex.ofReal_re] at hu hd
  rw [M.apply_trace,Matrix.trace_mul_comm]
  exact ⟨hu,by change (X*F).trace.re ≤ 2; linarith⟩

omit [DecidableEq J] in
theorem side_difference (A B' : Sq J) (ha : A.PosSemidef) (hb : B'.PosSemidef)
    {c : ℂ} (hc : 0 ≤ c) (ht : ((1-c) • A + B').trace = 1)
    {δ η : ℝ} (hm : c.re ≤ η) (hl : 1-A.trace.re ≤ δ) (hu : A.trace.re ≤ 2) :
    SplitCost ((1-c) • A + B' - A) (δ+4*η) := by
  refine ⟨B',c • A,hb,ha.smul hc,?_,?_⟩
  · rw [sub_smul,one_smul]
    abel
  rw [Matrix.trace_smul,smul_eq_mul,Complex.mul_re,← (Complex.nonneg_iff.mp hc).2,zero_mul,sub_zero]
  rw [Matrix.trace_add,Matrix.trace_smul,smul_eq_mul] at ht
  have h := congrArg Complex.re ht
  simp only [Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im,← (Complex.nonneg_iff.mp hc).2,sub_zero,zero_mul] at h
  have hle := mul_le_mul_of_nonneg_left hu (Complex.nonneg_iff.mp hc).1
  linarith

theorem side_trace_map (M : CPMap I J) (R : CPMap (B × I) J) (A : Sq B)
    (hr : R.krausSum = A ⊗ₖ M.krausSum + (1:Sq B) ⊗ₖ (1-M.krausSum))
    (ha : 0 ≤ A) {δ η : ℝ} (hu : ‖A‖ ≤ η) (ht : η ≤ 1)
    (hl : δ ≤ 1/2) (he : ‖1-M.krausSum‖ ≤ δ) (E : T → Sq J)
    (X : T → Sq I) (Z : T → Sq B) (hx : ∀ i, IsQuantumState (X i))
    (hz : ∀ i, IsQuantumState (Z i)) (hm : ∀ i, E i * M.apply (X i) = M.apply (X i))
    (hs : ∀ i, E i * R.apply (Z i ⊗ₖ X i) = R.apply (Z i ⊗ₖ X i)) :
    ∃ C : CPTPMap (B × I) J, ∀ i, E i * C.apply (Z i ⊗ₖ X i) = C.apply (Z i ⊗ₖ X i) ∧
      SplitCost (C.apply (Z i ⊗ₖ X i) - M.apply (X i)) (δ+4*η) := by
  have ha' := (CStarAlgebra.norm_le_one_iff_of_nonneg A ha).mp (hu.trans ht)
  obtain ⟨M',hM',hm'⟩ := side_main M _ (sub_nonneg.mpr ha')
  obtain ⟨P,hP,hp⟩ := trim_collect M' (fun _ : Unit => R)
  have he' : P.krausSum = 1 := by
    rw [hP,Fintype.sum_unique,hM',hr,← add_assoc,← add_kronecker,sub_add_cancel,
      ← kronecker_add,add_sub_cancel,one_kronecker_one]
  let C : CPTPMap (B × I) J := ⟨P,he'⟩
  refine ⟨C,?_⟩
  intro i
  have h := hz i
  have g := hx i
  let c := (A * Z i).trace
  have hc : 0 ≤ c := (positive_trace_product ha.posSemidef h.1).1
  have hu' : c.re ≤ η := by
    have hb := reserve_trace _ _ _ h.1 (trim_distance_order (IsSelfAdjoint.of_nonneg ha) hu)
    rw [Matrix.trace_mul_comm (Z i) A,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,h.2,
      Complex.real_smul,mul_one,Complex.ofReal_re] at hb
    exact hb
  have hf : C.apply (Z i ⊗ₖ X i) = (1-c) • M.apply (X i) + R.apply (Z i ⊗ₖ X i) := by
    change P.apply _ = _
    rw [hp,Fintype.sum_unique,hm',Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,h.2]
  have hp' : IsQuantumState (Z i ⊗ₖ X i) :=
    ⟨h.1.kronecker g.1,by rw [Matrix.trace_kronecker,h.2,g.2,mul_one]⟩
  have ht' := (C.apply_isQuantumState hp').2
  rw [hf] at ht' ⊢
  refine ⟨by rw [Matrix.mul_add,Matrix.mul_smul,hm,hs],?_⟩
  obtain ⟨hx',hy'⟩ := side_state_bound M _ g hl he
  exact side_difference _ _ (M.apply_posSemidef g.1) (R.apply_posSemidef hp'.1) hc ht' hu' hx' hy'

end SupportCompletion
