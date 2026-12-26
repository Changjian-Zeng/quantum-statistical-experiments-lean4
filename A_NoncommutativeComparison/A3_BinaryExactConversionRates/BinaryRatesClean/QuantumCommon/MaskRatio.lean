import QuantumCommon.MaskPrepare
import QuantumCommon.EdgeRegionScalar

/-! Equality at a single order and a constant likelihood ratio on the
common letters give an exact one-shot preparation. Private letters do
not enter the distribution assigned to the shared symbol. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {p q : I → ℝ} {x y : ℝ}

theorem ratio_prepare (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (hP : IsQuantumState (diagonal (fun i => (p i:ℂ))))
    (hQ : IsQuantumState (diagonal (fun i => (q i:ℂ))))
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (s : ℝ)
    (he : ∑ i, edgeSeg (p i) (q i) s = edgeSeg x y s)
    (hr : ∀ i, 0 < p i → 0 < q i → p i / q i = x / y) :
    Exact (ternary x y)
      (binaryRows (diagonal (fun i => (p i:ℂ))) (diagonal (fun i => (q i:ℂ)))) := by
  let w := fun i => if 0 < p i ∧ 0 < q i then p i / x else 0
  have hw (i : I) : 0 ≤ w i := by
    unfold w
    split
    · exact div_nonneg (hp i) hx.1.le
    · exact le_rfl
  have hxy : 0 < edgeSeg x y s := by
    rw [edgeSeg,ite_eq_left ⟨hx.1,hy.1⟩]
    exact mul_pos hx.1 (Real.exp_pos _)
  have hi (i : I) : x * w i ≤ p i ∧ y * w i ≤ q i ∧
      edgeSeg (p i) (q i) s = w i * edgeSeg x y s := by
    by_cases h : 0 < p i ∧ 0 < q i
    · have hs := hr i h.1 h.2
      have hs' : q i / p i = y / x := by simpa only [inv_div] using congrArg Inv.inv hs
      have hw' : p i / x = q i / y := by
        rw [div_eq_div_iff hx.1.ne' hy.1.ne',mul_comm (q i) x]
        exact (div_eq_div_iff h.2.ne' hy.1.ne').mp hs
      unfold w
      rw [ite_eq_left h]
      refine ⟨(mul_div_cancel₀ _ hx.1.ne').le,?_,?_⟩
      · rw [hw',mul_div_cancel₀ _ hy.1.ne']
      · simp only [edgeSeg,ite_eq_left h,ite_eq_left (And.intro hx.1 hy.1),hs']
        rw [← mul_assoc,div_mul_cancel₀ _ hx.1.ne']
    · simp [w,h,edgeSeg,hp i,hq i]
  have hsum : ∑ i, w i = 1 := by
    apply mul_right_cancel₀ hxy.ne'
    rw [Finset.sum_mul,one_mul]
    apply Eq.trans _ he
    exact Finset.sum_congr rfl fun i _ => (hi i).2.2.symm
  apply (ternary_exact_iff ⟨hx.1.le,hx.2⟩ ⟨hy.1.le,hy.2⟩ hP hQ).mpr
  refine ⟨diagonal (fun i => (w i:ℂ)), ⟨?_,?_⟩,?_,?_⟩
  · exact posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨hw i,rfl⟩
  · rw [trace_diagonal,← Complex.ofReal_sum,hsum,Complex.ofReal_one]
  · rw [← diagonal_smul,diagonal_sub,posSemidef_diagonal_iff]
    intro i
    rw [Pi.smul_apply,smul_eq_mul,sub_nonneg]
    exact_mod_cast (hi i).1
  · rw [← diagonal_smul,diagonal_sub,posSemidef_diagonal_iff]
    intro i
    rw [Pi.smul_apply,smul_eq_mul,sub_nonneg]
    exact_mod_cast (hi i).2.1

end QuantumCommon