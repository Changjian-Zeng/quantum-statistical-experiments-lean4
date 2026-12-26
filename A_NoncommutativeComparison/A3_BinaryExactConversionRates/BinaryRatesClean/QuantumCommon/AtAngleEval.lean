import QuantumCommon.AtAngleSupport
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I α : Type} [Fintype I] [Fintype α] {M : Sq I} {v : α → ℝ} {E : α → Sq I}

def atAngleEval (v : α → ℝ) (E : α → Sq I) (x : ℝ) : Sq I :=
  ∑ i, ((v i ^ (x/2) : ℝ):ℂ) • E i

theorem AtSpectrum.eval_star (h : AtSpectrum M v E) (x : ℝ) :
    (atAngleEval v E x).IsHermitian := by
  unfold Matrix.IsHermitian atAngleEval
  simp [conjTranspose_sum, conjTranspose_smul, (h.herm _).eq]

theorem AtSpectrum.eval_zero (_h : AtSpectrum M v E) :
    atAngleEval v E 0 = ∑ i, E i := by
  simp [atAngleEval]

theorem AtSpectrum.eval_left (h : AtSpectrum M v E) {N : Sq I} {t : ℝ}
    (ht : 0 < t) (hn : M * N = (t:ℂ) • N) (x : ℝ) :
    atAngleEval v E x * N = ((t^(x/2):ℝ):ℂ) • N := by
  have hn' := congrArg (fun A => A * N) h.support
  rw [Matrix.mul_assoc, hn, Matrix.mul_smul] at hn'
  have hs : (∑ i, E i) * N = N :=
    smul_right_injective _ (show (t:ℂ) ≠ 0 by exact_mod_cast ht.ne') hn'
  unfold atAngleEval
  conv_rhs => rw [← hs, Matrix.sum_mul, Finset.smul_sum]
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul]
  by_cases he : v i = t
  · rw [he]
  have e : E i * N = 0 := by
    by_contra hne
    have heq := congrArg (E i * ·) hn
    rw [← Matrix.mul_assoc, h.eigR, Matrix.smul_mul, Matrix.mul_smul] at heq
    exact he (Complex.ofReal_injective (smul_left_injective ℂ hne heq))
  rw [e,smul_zero,smul_zero]

theorem AtSpectrum.eval_right (h : AtSpectrum M v E) {N : Sq I} {t : ℝ}
    (ht : 0 < t) (hn : N * M = (t:ℂ) • N) (x : ℝ) :
    N * atAngleEval v E x = ((t^(x/2):ℝ):ℂ) • N := by
  have hm : M.IsHermitian := by
    rw [← h.expand]
    unfold Matrix.IsHermitian
    simp [conjTranspose_sum, conjTranspose_smul, (h.herm _).eq]
  have he : M * Nᴴ = (t:ℂ) • Nᴴ := by
    simpa [conjTranspose_smul,hm.eq] using congrArg Matrix.conjTranspose hn
  simpa [conjTranspose_smul,(h.eval_star x).eq] using
    congrArg Matrix.conjTranspose (h.eval_left ht he x)

theorem AtSpectrum.eval_support (h : AtSpectrum M v E) {S : Sq I} (hs : S * M = M) (x : ℝ) :
    S * atAngleEval v E x = atAngleEval v E x := by
  rw [atAngleEval, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := congrArg (fun A => A * E i) hs
  rw [Matrix.mul_assoc, h.eig, Matrix.mul_smul] at e
  have hi : S * E i = E i := smul_right_injective _
    (show (v i:ℂ) ≠ 0 by exact_mod_cast (h.pos i).ne') e
  rw [Matrix.mul_smul, hi]

end QuantumCommon
