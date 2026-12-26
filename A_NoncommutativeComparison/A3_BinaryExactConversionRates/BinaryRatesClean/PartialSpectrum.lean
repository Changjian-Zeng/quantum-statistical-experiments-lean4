import ExtraTrace
import TargetTrace

noncomputable section
namespace RegularBridge
open Matrix QuantumCommon QCert Real WindowBridge
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {D J I K : Type} [Fintype D] [Fintype J] [Fintype I] [Fintype K]
    [DecidableEq D] [DecidableEq J]
    {A : I → Sq (D × J)} {R : K → Sq D} {S : J → Sq J}
    {a : I → ℝ} {d : J → ℝ} {y : K → ℝ} {s : ℝ}

def weightedPartial (M : Sq J) (X : Sq (D × J)) : Sq D :=
  Matrix.of fun x y => ∑ j, ∑ l, M j l * X (x,l) (y,j)

omit [DecidableEq D] [DecidableEq J] in
theorem weighted_partial_read (P : Sq D) (M : Sq J) (X : Sq (D × J)) :
    (P * weightedPartial M X).trace = ((P ⊗ₖ M) * X).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,weightedPartial,Matrix.of_apply,
    Fintype.sum_prod_type,kroneckerMap_apply,Finset.mul_sum,mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

def partialKernel (A : I → Sq (D × J)) (R : K → Sq D) (S : J → Sq J)
    (k : K) (j : J) (i : I) : ℝ := ((R k ⊗ₖ S j) * A i).trace.re

theorem partial_kernel_nonneg (pa : ProjectionFamily A) (pr : ProjectionFamily R)
    (ps : ProjectionFamily S) (k : K) (j : J) (i : I) : 0 ≤ partialKernel A R S k j i :=
  (Complex.nonneg_iff.mp (positive_trace_product
    ((atAngle_proj_pos (pr.herm k) (pr.idem k)).kronecker
      (atAngle_proj_pos (ps.herm j) (ps.idem j)))
    (atAngle_proj_pos (pa.herm i) (pa.idem i))).1).1

theorem partial_kernel_row (pa : ProjectionFamily A) (pr : ProjectionFamily R)
    (ps : ProjectionFamily S) (tr : ∀ k, (R k).trace.re = 1)
    (ts : ∀ j, (S j).trace.re = 1) (k : K) (j : J) :
    ∑ i, partialKernel A R S k j i = 1 := by
  have ri := (Complex.nonneg_iff.mp
    (atAngle_proj_pos (pr.herm k) (pr.idem k)).trace_nonneg).2
  have si := (Complex.nonneg_iff.mp
    (atAngle_proj_pos (ps.herm j) (ps.idem j)).trace_nonneg).2
  unfold partialKernel
  rw [← Complex.re_sum,← Matrix.trace_sum,← Matrix.mul_sum,pa.total,Matrix.mul_one,
    trace_kronecker,Complex.mul_re,tr,ts,← ri,← si]
  norm_num

omit [Fintype I] in
theorem partial_kernel_col (pr : ProjectionFamily R) (ps : ProjectionFamily S)
    (ta : ∀ i, (A i).trace.re = 1) (i : I) :
    ∑ k, ∑ j, partialKernel A R S k j i = 1 := by
  have tot : (∑ k, ∑ j, R k ⊗ₖ S j) = 1 := by
    rw [← one_kronecker_one,← pr.total,← ps.total]
    ext ⟨x,y⟩ ⟨z,w⟩ : 1
    simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [partialKernel,← Complex.re_sum,← Matrix.trace_sum,← Matrix.sum_mul,tot,
    Matrix.one_mul,ta]

omit [DecidableEq D] [DecidableEq J] [Fintype K] in
theorem partial_kernel_eval (A : I → Sq (D × J)) (R : K → Sq D) (S : J → Sq J)
    (a : I → ℝ) (b : J → ℝ) (k : K) :
    ((R k ⊗ₖ binEval S b) * binEval A a).trace.re =
      ∑ j, ∑ i, partialKernel A R S k j i * (b j * a i) := by
  have e : R k ⊗ₖ binEval S b = ∑ j, b j • (R k ⊗ₖ S j) := by
    ext ⟨x,y⟩ ⟨z,w⟩ : 1
    simp only [binEval,Matrix.sum_apply,Matrix.smul_apply,kroneckerMap_apply,
      Finset.mul_sum,← Complex.coe_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [binEval,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,
    Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul,partialKernel]
  ring

theorem projection_read (pr : ProjectionFamily R) (tr : ∀ k, (R k).trace.re = 1)
    (y : K → ℝ) (k : K) : (R k * binEval R y).trace.re = y k := by
  classical
  rw [binEval, Matrix.mul_sum,Finset.sum_eq_single k,Matrix.mul_smul,pr.idem,
    Matrix.trace_smul,Complex.smul_re,tr,smul_eq_mul,mul_one]
  · intro j _ ne
    rw [Matrix.mul_smul,pr.orth k j ne.symm,smul_zero]
  · simp

theorem partial_spectrum (pa : ProjectionFamily A) (pr : ProjectionFamily R)
    (ps : ProjectionFamily S) (ta : ∀ i, (A i).trace.re = 1)
    (tr : ∀ k, (R k).trace.re = 1) (ts : ∀ j, (S j).trace.re = 1)
    (readout : ∀ k, (R k * binEval R y).trace.re =
      ((R k ⊗ₖ binEval S (fun j => (d j)^s)) * binEval A a).trace.re) :
    ∃ q : K → J → I → ℝ, (∀ k j i, 0 ≤ q k j i) ∧
      (∀ k j, ∑ i, q k j i = 1) ∧ (∀ i, ∑ k, ∑ j, q k j i = 1) ∧
      ∀ k, y k = ∑ j, ∑ i, q k j i * ((d j)^s * a i) := by
  refine ⟨partialKernel A R S,partial_kernel_nonneg pa pr ps,partial_kernel_row pa pr ps tr ts,
    partial_kernel_col pr ps ta,?_⟩
  intro k
  exact (projection_read pr tr y k).symm.trans ((readout k).trans
    (partial_kernel_eval A R S a (fun j => (d j)^s) k))

theorem partial_bound {v : ℝ} (pa : ProjectionFamily A) (pr : ProjectionFamily R)
    (ps : ProjectionFamily S) (ta : ∀ i, (A i).trace.re = 1)
    (tr : ∀ k, (R k).trace.re = 1) (ts : ∀ j, (S j).trace.re = 1)
    (hd : ∀ j, 0 < d j) (ha : ∀ i, 0 ≤ a i) (hv : 0 < v) (total : ∑ j, d j = v)
    (hs : -1 < s) (hu : s < 1) (ne : s ≠ 0)
    (hB : binEval R y = weightedPartial (binEval S (fun j => (d j)^s)) (binEval A a)) :
    let p := (1-s)⁻¹
    let L := v^(-s)*(∑ k, (y k)^p)^((1:ℝ)/p)
    let H := (∑ i, (a i)^p)^((1:ℝ)/p)
    (0 < s → L ≤ H) ∧ (s < 0 → H ≤ L) := by
  obtain ⟨q,hq,row,col,e⟩ := partial_spectrum (a := a) (y := y) (d := d) (s := s)
    pa pr ps ta tr ts (fun k => by rw [hB,weighted_partial_read])
  rw [funext e]
  exact extra_trace hd ha hq hv total row col hs hu ne

end RegularBridge
#print axioms RegularBridge.weightedPartial
#print axioms RegularBridge.weighted_partial_read
#print axioms RegularBridge.partialKernel
#print axioms RegularBridge.partial_kernel_nonneg
#print axioms RegularBridge.partial_kernel_row
#print axioms RegularBridge.partial_kernel_col
#print axioms RegularBridge.partial_kernel_eval
#print axioms RegularBridge.projection_read
#print axioms RegularBridge.partial_spectrum
#print axioms RegularBridge.partial_bound
