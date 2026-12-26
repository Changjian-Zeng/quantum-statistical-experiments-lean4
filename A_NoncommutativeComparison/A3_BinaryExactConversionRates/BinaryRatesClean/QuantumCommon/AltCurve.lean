import QuantumCommon.AltDomain

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


/-- The logarithmic value is used at zero. -/
def altCurve (u : WinFace X) (d s : ℝ) : Sq u.W :=
  binEval (binEffects ((u.weakPos.1.eigenvectorUnitary : Sq u.H)ᴴ * u.J))
    (fun i => winSlope (d * (u.weakPos.1.eigenvalues i)⁻¹) s)

omit [DecidableEq I] in
theorem altCurve_continuous (u : WinFace X) {d : ℝ} (hd : 0 < d) :
    Continuous (altCurve u d) := by
  unfold altCurve binEval
  apply continuous_finsetSum
  intro i _
  exact (winSlope_cont (mul_pos hd (inv_pos.mpr (u.weakPos.eigenvalues_pos i)))).smul
    continuous_const

omit [DecidableEq I] in
theorem altCurve_eq (u : WinFace X) {d s : ℝ} (hd : 0 < d) (hs : s ≠ 0) :
    altCurve u d s = (-s⁻¹) • (1 : Sq u.W) + (s⁻¹*d^s) • winPower u.weakPos u.J s := by
  unfold altCurve
  rw [winMesh_eval _ u.weakPos.eigenvalues_pos hd hs,winGram u.weakPos u.hj]
  rfl

omit [DecidableEq I] in
theorem altCurve_hermitian (u : WinFace X) (d s : ℝ) : (altCurve u d s).IsHermitian := by
  unfold altCurve binEval
  rw [IsHermitian,conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [conjTranspose_smul,(binEffects_psd _ i).1.eq,star_trivial]

def altPath (u : WinFace X) (v : WinFace Y) (c s : ℝ) (C : Sq (u.W × v.W)) : Sq u.W :=
  altCurve u 1 s - winDual C (altCurve v c⁻¹ s)

omit [DecidableEq I] [DecidableEq G] in
theorem altPath_at (u : WinFace X) (v : WinFace Y) (c s : ℝ) :
    Continuous (altPath u v c s) := by
  have hc (Z : Sq u.W) : Continuous (fun C : Sq (u.W × v.W) => linearOfChoi C Z) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun C : Sq (u.W × v.W) => ∑ a, ∑ b, Z a b * C (a,i) (b,j))
    fun_prop
  have hd (M : Sq v.W) : Continuous (fun C : Sq (u.W × v.W) => winDual C M) := by
    apply continuous_matrix
    intro i j
    exact (Continuous.mul (continuous_const (y := M)) (hc (Matrix.single j i 1))).matrix_trace
  exact (continuous_const (y := altCurve u 1 s)).sub (hd _)

omit [DecidableEq I] [DecidableEq G] in
theorem altPath_continuous (u : WinFace X) (v : WinFace Y) (hc : 0 < c)
    (C : Sq (u.W × v.W)) : Continuous (fun s => altPath u v c s C) := by
  apply (altCurve_continuous u one_pos).sub
  apply continuous_matrix
  intro i j
  exact ((altCurve_continuous v (inv_pos.mpr hc)).mul
    (continuous_const (y := linearOfChoi C (Matrix.single j i 1)))).matrix_trace

omit [DecidableEq I] [DecidableEq G] in
theorem altPath_line (u : WinFace X) (v : WinFace Y) (c s : ℝ)
    (C D : Sq (u.W × v.W)) (a b : ℝ) (hab : a+b=1) :
    altPath u v c s (a • C + b • D) =
      a • altPath u v c s C + b • altPath u v c s D := by
  have hd (M : Sq v.W) : winDual (a • C + b • D) M =
      a • winDual C M + b • winDual D M := by
    ext i j : 1
    simp only [winDual, of_apply, altChoi_mix, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul,
      Matrix.add_apply, Matrix.smul_apply]
  unfold altPath
  rw [hd,smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]

end QuantumCommon
