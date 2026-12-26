import Mix

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Matrix Unitary
open scoped ComplexOrder
namespace QCert

theorem rightS_floor : (rightS - (rare:ℂ) • (1 : Sq Bit)).PosSemidef := by
  have he : rightS - (rare:ℂ) • (1 : Sq Bit) = two (freq-rare) 0 := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [rightS,two,realDiag,diagonal_apply,Matrix.one_apply,Matrix.cons_val,freq,rare,noise]
  rw [he]
  apply PosSemidef.diagonal
  intro i
  apply Complex.real_le_real.mpr
  fin_cases i <;> norm_num [freq,rare,noise]

theorem right_floor : (rightR - (rare:ℂ) • (1 : Sq Bit)).PosSemidef := by
  have he := rightS_floor.mul_mul_conjTranspose_same (turn noise)
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    turn_star,turn_sq (by norm_num [noise]) (by norm_num [noise])] at he
  rw [rightR,tilt,turn_star]
  exact he

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Half the sum of absolute eigenvalues of the Hermitian difference. -/
def traceDist (W A : Sq I) (hw : W.IsHermitian) (ha : A.IsHermitian) : ℝ :=
  (∑ i, |(hw.sub ha).eigenvalues i|) / 2

theorem small_re_trace {U : Sq I} (hu : Uᴴ * U = 1) (p : I → ℝ) :
    (U * realDiag p * Uᴴ).trace.re = ∑ i, p i := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul,
    realDiag, trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem dist_exact {W A : Sq I} (hw : W.IsHermitian) (ha : A.IsHermitian)
    (ht : W.trace = A.trace) :
    ∃ P N : Sq I, P.PosSemidef ∧ N.PosSemidef ∧ W - A = P - N ∧
      P.trace.re = traceDist W A hw ha ∧ N.trace.re = traceDist W A hw ha := by
  let h := hw.sub ha
  let U : Sq I := h.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := coe_star_mul_self h.eigenvectorUnitary
  let d := h.eigenvalues
  let p (i : I) := (|d i| + d i) / 2
  let q (i : I) := (|d i| - d i) / 2
  have hp : (realDiag p).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    apply Complex.real_le_real.mpr
    unfold p
    linarith [neg_le_abs (d i)]
  have hq : (realDiag q).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    apply Complex.real_le_real.mpr
    unfold q
    linarith [le_abs_self (d i)]
  have he : realDiag p - realDiag q = realDiag d := by
    rw [realDiag,realDiag,realDiag,diagonal_sub]
    congr 1
    funext i
    simp only [← Complex.ofReal_sub]
    congr 1
    unfold p q
    ring
  have hd : (∑ i, d i) = 0 := by
    rw [← small_re_trace hu d]
    change (h.eigenvectorUnitary.val * realDiag h.eigenvalues *
      (h.eigenvectorUnitary.val)ᴴ).trace.re = 0
    rw [← spec_eq h, trace_sub, ht, sub_self, Complex.zero_re]
  refine ⟨_, _, hp.mul_mul_conjTranspose_same U, hq.mul_mul_conjTranspose_same U,
    ?_, ?_, ?_⟩
  · rw [← Matrix.sub_mul, ← Matrix.mul_sub, he]
    exact spec_eq h
  · rw [small_re_trace hu]
    unfold p
    rw [← Finset.sum_div, Finset.sum_add_distrib, hd, add_zero]
    rfl
  · rw [small_re_trace hu]
    unfold q
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hd, sub_zero]
    rfl

theorem dist_split {W A : Sq I} {δ : ℝ} (hw : W.IsHermitian) (ha : A.IsHermitian)
    (ht : W.trace = A.trace) (hd : traceDist W A hw ha ≤ δ) :
    ∃ P N : Sq I, P.PosSemidef ∧ N.PosSemidef ∧ W - A = P - N ∧ P.trace.re ≤ δ := by
  obtain ⟨P,N,hp,hn,he,htr,_⟩ := dist_exact hw ha ht
  exact ⟨P,N,hp,hn,he,htr.le.trans hd⟩

end QCert
#print axioms QCert.rightS_floor
#print axioms QCert.right_floor
#print axioms QCert.traceDist
#print axioms QCert.small_re_trace
#print axioms QCert.dist_exact
#print axioms QCert.dist_split
