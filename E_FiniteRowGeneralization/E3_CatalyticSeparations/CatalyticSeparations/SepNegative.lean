import SepStates
import Coherence.Obstruction
import CommonRanges

namespace CatSep
open QuantumCommon QCert BlockDiagMemory Matrix
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

variable {k : ℕ}

def P : Sq (Fin 3) := diagonal ![0,0,1]
def Q : Sq (Fin 2) := !![0,0;0,1]

theorem src_kernel (k : ℕ) : CatSepAnchor.KernelProj (src k 0) P := by
  refine ⟨?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P,src,diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro v hv
    have h := congrFun hv 0
    have g := congrFun hv 1
    norm_num [src,mulVec_diagonal] at h g
    funext i
    fin_cases i <;> norm_num [P,mulVec_diagonal,h,g]

theorem dst_kernel : CatSepAnchor.KernelProj center Q := by
  refine ⟨?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [center,Q,Matrix.mul_apply,Fin.sum_univ_two]
  · intro v hv
    have hv0 := congrFun hv 0
    simp [center,mulVec,dotProduct,Fin.sum_univ_two] at hv0
    funext i
    fin_cases i <;> simp [Q,mulVec,dotProduct,Fin.sum_univ_two,hv0]

theorem forced_entry (hk : 2 ≤ k) {Z : Fin 3 → Sq (Fin 2)} (hz : Z 0 = center) :
    CommonReturn (src k) Z → 2 * (Z 1 0 1).re - (Z 2 0 1).re = 0 := by
  rintro ⟨G,fg,dg,K,hK,hR,Φ,hΦ⟩
  let f : Fin 2 → Fin 3 := ![1,2]
  let p : Fin 2 → ℝ := ![w k,2*w k]
  have cap (i : Fin 2) : P * src k (f i) * P = p i • P := by
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      norm_num [P,src,p,f,diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ,Complex.real_smul]
  have mass (i : Fin 2) : 0 < p i := by
    have hp := w_pos hk
    fin_cases i <;> simp [p] <;> positivity
  have eq := (CatSepAnchor.necessary (X := src k) (Y := Z) (U := Φ.kraus) 0 f p
    (fun i => (src_state hk i).1) (src_kernel k) (by rw [hz]; exact dst_kernel : CatSepAnchor.KernelProj (Z 0) Q) mass cap
    (fun i => (hK i).1) (fun i => (hK i).2) hR hΦ).2 ![2,-1]
  have pre : (∑ i : Fin 2, (![2,-1] : Fin 2 → ℂ) i • (src k (f i) * P)) = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [Fin.sum_univ_two, P,src,f,diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  have e := congrArg (fun M : Sq (Fin 2) => M 0 1) (eq pre)
  have er := congrArg Complex.re e
  norm_num [Fin.sum_univ_two,f,Q,Matrix.mul_apply] at er
  linarith

theorem gap (k : ℕ) : 2 * (dst k true 1 0 1).re - (dst k true 2 0 1).re = 2 * t k := by
  norm_num [dst,mix,center,side]
  ring

theorem no_common (hk : 2 ≤ k) : ¬ CommonReturn (src k) (dst k true) := by
  intro h
  have e := forced_entry hk (Z := dst k true) rfl h
  linarith [gap k, t_pos hk]

theorem fixed_gap (hk : 2 ≤ k) {Z : Fin 3 → Sq (Fin 2)}
    (hz : Z 0 = center) {δ : ℝ} (hd : δ < t k / 3)
    (he : ∀ i, i ≠ 0 → (CFC.abs (Z i - dst k true i)).trace.re / 2 ≤ δ) :
    ¬ CommonReturn (src k) Z := by
  intro h
  have le (i : Fin 3) (hi : i ≠ 0) :
      |(Z i 0 1).re - (dst k true i 0 1).re| ≤ 2 * δ :=
    (Complex.abs_re_le_norm ((Z i - dst k true i) 0 1)).trans
      ((CatSepAnchor.entryBound _ 0 1).trans (mul_le_mul_of_nonneg_left (he i hi) (by norm_num)))
  have a := abs_le.mp (le 1 (by decide))
  have b := abs_le.mp (le 2 (by decide))
  linarith [forced_entry hk hz h, gap k]

end CatSep
