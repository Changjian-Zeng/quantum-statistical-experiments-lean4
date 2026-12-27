import CtTrimColumn

namespace CentralTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I J H : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H]

def SplitCost (X : Sq I) (b : ℝ) : Prop :=
  ∃ A B : Sq I, A.PosSemidef ∧ B.PosSemidef ∧ X = A-B ∧ A.trace.re + B.trace.re ≤ b

omit [DecidableEq I] in
theorem split_sum {G : Type} [Fintype G] (X : G → Sq I) (b : G → ℝ)
    (h : ∀ g, SplitCost (X g) (b g)) :
    SplitCost (∑ g, X g) (∑ g, b g) := by
  choose A B hA hB he ht using h
  refine ⟨∑ g, A g,∑ g, B g,Matrix.posSemidef_sum _ (fun g _ => hA g),
    Matrix.posSemidef_sum _ (fun g _ => hB g),?_,?_⟩
  · simp_rw [he,sum_sub_distrib]
  rw [trace_sum,trace_sum,Complex.re_sum,Complex.re_sum,← sum_add_distrib]
  exact Finset.sum_le_sum fun g _ => ht g

omit [DecidableEq I] in
theorem split_add {X Y : Sq I} {b c : ℝ} (h : SplitCost X b) (g : SplitCost Y c) :
    SplitCost (X + Y) (b+c) := by
  obtain ⟨A,B,hA,hB,rfl,ht⟩ := h
  obtain ⟨C,D,hC,hD,rfl,hu⟩ := g
  refine ⟨A+C,B+D,hA.add hC,hB.add hD,by abel,?_⟩
  rw [trace_add,trace_add,Complex.add_re,Complex.add_re]
  linarith

omit [DecidableEq I] in
theorem split_mono {X : Sq I} {b c : ℝ} (h : SplitCost X b) (g : b ≤ c) :
    SplitCost X c := by
  obtain ⟨A,B,hA,hB,rfl,ht⟩ := h
  exact ⟨A,B,hA,hB,rfl,ht.trans g⟩

omit [DecidableEq I] in
theorem split_scale {X : Sq I} {b : ℝ} (h : SplitCost X b) {r : ℝ} (hr : 0 ≤ r) :
    SplitCost ((r:ℂ) • X) (r*b) := by
  obtain ⟨A,B,hA,hB,rfl,ht⟩ := h
  have hr' : (0:ℂ) ≤ r := Complex.real_le_real.mpr hr
  refine ⟨_,_,hA.smul hr',hB.smul hr',smul_sub _ _ _,?_⟩
  simp only [trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,← mul_add]
  exact mul_le_mul_of_nonneg_left ht hr

omit [DecidableEq I] in
theorem split_scale_back {X : Sq I} {b r : ℝ} (hr : 0 < r)
    (h : SplitCost ((r:ℂ) • X) (r*b)) : SplitCost X b := by
  have h' := split_scale h (inv_pos.mpr hr).le
  rwa [Complex.ofReal_inv,inv_smul_smul₀ (by exact_mod_cast hr.ne'),inv_mul_cancel_left₀ hr.ne'] at h'

theorem split_trace_bound {X : Sq I} {b : ℝ} (h : SplitCost X b) :
    2 * halfTrace X ≤ b := by
  obtain ⟨A,B,hA,hB,rfl,ht⟩ := h
  rw [halfTrace_sub hA.1 hB.1,traceDist,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  let H := hA.1.sub hB.1
  let U : Sq I := H.eigenvectorUnitary
  have hl : Uᴴ * U = 1 := Unitary.coe_star_mul_self H.eigenvectorUnitary
  have hr : U * Uᴴ = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  have t (M : Sq I) : M.trace.re = ∑ i, ((Uᴴ*M*U) i i).re := by
    have h' : (Uᴴ * M * U).trace = M.trace := by rw [trace_mul_cycle,hr,Matrix.one_mul]
    rw [← h']
    simp only [Matrix.trace,Matrix.diag,Complex.re_sum]
  let d := H.eigenvalues
  have e : Uᴴ*A*U - Uᴴ*B*U = realDiag d := by
    have hs : A-B = U * realDiag H.eigenvalues * Uᴴ := spec_eq H
    rw [← Matrix.sub_mul,← Matrix.mul_sub,hs,← Matrix.mul_assoc,← Matrix.mul_assoc,hl,
      Matrix.one_mul,Matrix.mul_assoc,hl,Matrix.mul_one]
  apply le_trans _ ht
  rw [t A,t B,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have a := (Complex.nonneg_iff.mp ((hA.conjTranspose_mul_mul_same U).diag_nonneg (i := i))).1
  have b' := (Complex.nonneg_iff.mp ((hB.conjTranspose_mul_mul_same U).diag_nonneg (i := i))).1
  have g := congrArg (fun M : Sq I => (M i i).re) e
  simp only [Matrix.sub_apply,Complex.sub_re,realDiag,diagonal_apply_eq,Complex.ofReal_re] at g
  change |d i| ≤ _
  rw [← g]
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

theorem trim_sandwich_trace (K : Matrix H I ℂ) (X : Sq I) (hx : IsQuantumState X) :
    (Kᴴ * K * X).trace.re ≤ ‖K‖ ^ 2 := by
  have hu : Kᴴ * K ≤ ((‖K‖ ^ 2:ℝ):ℂ) • (1:Sq I) := by
    have he := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg ‖K‖)
      (posSemidef_conjTranspose_mul_self K).nonneg).mp
      (by rw [l2_opNorm_conjTranspose_mul_self,sq])
    simpa only [Algebra.algebraMap_eq_smul_one,Complex.coe_smul] using he
  rw [Matrix.trace_mul_comm]
  apply (reserve_trace _ _ _ hx.1 hu).trans
  rw [Matrix.mul_smul,Matrix.mul_one,trace_smul,hx.2,smul_eq_mul,mul_one,Complex.ofReal_re]

end CentralTargetRates
