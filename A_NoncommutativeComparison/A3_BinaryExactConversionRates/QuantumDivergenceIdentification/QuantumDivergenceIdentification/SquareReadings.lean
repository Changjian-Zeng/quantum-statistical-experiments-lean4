import QuantumDivergenceIdentification.SquareKernels
import QuantumDivergenceIdentification.SquareRootLaws

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder
open WordFixed Real
set_option maxHeartbeats 1600000


theorem atG_product (X Y : Rows)
    (nx : X.val 0 * X.val 1 ≠ 0) (ny : Y.val 0 * Y.val 1 ≠ 0)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    atG (X.product Y).val u v = atG X.val u v + atG Y.val u v := by
  have ex := kernel_ne X nx hu hv
  have ey := kernel_ne Y ny hu hv
  unfold atG
  rw [kernel_product]
  change atSchattenCost (atKernel X.val u v ⊗ₖ atKernel Y.val u v) ((u+v)/2) = _
  unfold atSchattenCost
  by_cases h : (u+v)/2 = 0
  · simp only [h,ite_true,topRoot_product]
    rw [Real.log_mul (topRoot_pos ex).ne' (topRoot_pos ey).ne',mul_add]
  have hs : 0 < (u+v)/2 := lt_of_le_of_ne (by linarith [hu.1,hv.1]) (Ne.symm h)
  simp only [ite_eq_right h,moment_kron]
  rw [Real.log_mul (atMoment_pos ex hs).ne' (atMoment_pos ey hs).ne',mul_add]

theorem atG_moment (X : Rows) (nx : X.val 0 * X.val 1 ≠ 0)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (ne : u+v ≠ 0) :
    Real.exp (-atG X.val u v / (u+v)) = atMoment (atKernel X.val u v) ((u+v)/2) := by
  have hs : 0 < (u+v)/2 := by
    have a := lt_of_le_of_ne (add_nonneg hu.1 hv.1) ne.symm
    positivity
  rw [atG,atSchattenCost,ite_eq_right hs.ne']
  have e (x : ℝ) : -(-2*((u+v)/2)*x)/(u+v) = x := by
    field_simp
  rw [e,Real.exp_log (atMoment_pos (kernel_ne X nx hu hv) hs)]

theorem atG_blocks_moment (X Y : Rows) {u v p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (huv : 0 < u+v) :
    atG (fun i => blk (p • X.val i) (q • Y.val i)) u v =
    -(u+v) * Real.log (p * atMoment (atKernel X.val u v) ((u+v)/2) +
      q * atMoment (atKernel Y.val u v) ((u+v)/2)) := by
  have hs := half_pos huv
  rw [atG,kernel_blocks X Y hp hq,atSchattenCost,ite_eq_right hs.ne',
    moment_blocks,moment_scale _ hp hs,moment_scale _ hq hs]
  ring

theorem atG_blocks (X Y : Rows)
    (nx : X.val 0 * X.val 1 ≠ 0) (ny : Y.val 0 * Y.val 1 ≠ 0)
    {u v p : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hp : p ∈ Ioo (0:ℝ) 1) (ne : u+v ≠ 0) :
    atG (fun i => blk (p • X.val i) ((1-p) • Y.val i)) u v =
    -(u+v) * Real.log (p * Real.exp (-atG X.val u v / (u+v)) +
      (1-p) * Real.exp (-atG Y.val u v / (u+v))) := by
  rw [atG_moment X nx hu hv ne,atG_moment Y ny hu hv ne]
  exact atG_blocks_moment X Y hp.1 (sub_pos.mpr hp.2)
    (lt_of_le_of_ne (add_nonneg hu.1 hv.1) ne.symm)

theorem atG_blocks_zero (X Y : Rows)
    (nx : X.val 0 * X.val 1 ≠ 0) (ny : Y.val 0 * Y.val 1 ≠ 0)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    atG (fun i => blk (p • X.val i) ((1-p) • Y.val i)) 0 0 =
    min (atG X.val 0 0) (atG Y.val 0 0) := by
  have hi : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have ex := topRoot_pos (kernel_ne X nx hi hi)
  have ey := topRoot_pos (kernel_ne Y ny hi hi)
  unfold atG
  rw [kernel_blocks X Y hp.1 (sub_pos.mpr hp.2)]
  simp only [add_zero,zero_div,Real.rpow_zero,one_smul,atSchattenCost,ite_true,blk,topRoot_blocks]
  rcases le_total (atTopRoot (atKernel X.val 0 0)) (atTopRoot (atKernel Y.val 0 0)) with h|h
  · rw [max_eq_right h,min_eq_right (by linarith [Real.log_le_log ex h])]
  rw [max_eq_left h,min_eq_left (by linarith [Real.log_le_log ey h])]

end QuantumDivergenceIdentification
