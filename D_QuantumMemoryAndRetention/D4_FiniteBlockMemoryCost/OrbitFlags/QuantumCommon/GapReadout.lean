import QuantumCommon.GapPhase
import QuantumCommon.GapSplit
import QuantumCommon.GapReadPower

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {E J : Type} [Fintype E] [DecidableEq E] [Fintype J] {n : ℕ}
    {w z : E → ℝ} {v : E → E → ℂ}
    {D : J → Matrix (Fin n → E) (Fin n → E) ℂ}

def readWord (w : E → ℝ) (v : E → E → ℂ)
    (D : J → Matrix (Fin n → E) (Fin n → E) ℂ) (j : J) (q : Fin n → E) : ℝ :=
  gapWordWeight w q * (star (gapWord v q) ⬝ᵥ (D j *ᵥ gapWord v q)).re

private theorem read_dot {T : Type} [Fintype T] (A : Matrix T T ℂ) (x : T → ℂ) :
    (A * vecProj x).trace = star x ⬝ᵥ (A *ᵥ x) := by
  rw [vecProj, Matrix.mul_vecMulVec]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct, mul_comm]

theorem read_word_mass
    (hd : ∀ j, (D j).PosSemidef) (hs : ∑ j, D j = 1)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hv : ∀ i, ∑ t, ‖v i t‖ ^ 2 = 1) :
    (∀ j q, 0 ≤ readWord w v D j q) ∧ ∑ j, ∑ q, readWord w v D j q = 1 := by
  constructor
  · intro j q
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => hw _)
      (Complex.nonneg_iff.mp ((hd j).dotProduct_mulVec_nonneg _)).1
  · have ht' (q : Fin n → E) : ∑ j, readWord w v D j q = gapWordWeight w q := by
      have h := (vecProj_isQuantumState (v := gapWord v q) (gap_word_unit hv q)).2
      unfold readWord
      simp_rw [← read_dot]
      rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul,
        hs, Matrix.one_mul, h, Complex.one_re, mul_one]
    rw [Finset.sum_comm]
    simp_rw [ht']
    simpa [ht, gapWordWeight] using (Fintype.prod_sum (fun (_ : Fin n) i => w i)).symm

def phaseMatrix (v : E → E → ℂ) (w z : E → ℝ) (t : ℝ) : Matrix E E ℂ :=
  ∑ i, (w i : ℂ) • gapPhase (t * z i) • vecProj (v i)

omit [DecidableEq E] [Fintype J] in
theorem phase_trace (z : E → ℝ) (t : ℝ) (hd : ∀ j, (D j).PosSemidef) (j : J) :
    (D j * tensorPowerMat (phaseMatrix v w z t) n).trace =
      probeChar (readWord w v D) (gapWordSlope z) t j := by
  have h : phaseMatrix v w z t =
      ∑ i, (w i : ℂ) • vecMulVec (gapPhase (t * z i) • v i) (star (v i)) := by
    apply Finset.sum_congr rfl
    intro i _
    ext
    simp [vecProj]
  rw [gap_tensor_decomp h, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl ?_
  intro q _
  have hz : (fun r : Fin n → E => ∏ a, (gapPhase (t*z (q a)) • v (q a)) (r a)) =
      gapPhase (t * gapWordSlope z q) • gapWord v q := by
    ext r
    simp only [Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,gapWord,gapWordSlope,
      gapPhase, Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  rw [hz]
  have hm (u : ℂ) (x : (Fin n → E) → ℂ) :
      vecMulVec (u • x) (star x) = u • vecProj x := by ext; simp [vecProj]
  change (D j * ((gapWordWeight w q : ℂ) • vecMulVec
    (gapPhase (t * gapWordSlope z q) • gapWord v q) (star (gapWord v q)))).trace = _
  rw [hm,Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,read_dot,
    readWord,Complex.ofReal_mul]
  have hd' : ((star (gapWord v q) ⬝ᵥ (D j *ᵥ gapWord v q)).re : ℂ) =
      star (gapWord v q) ⬝ᵥ (D j *ᵥ gapWord v q) :=
    Complex.ext rfl (Complex.nonneg_iff.mp ((hd j).dotProduct_mulVec_nonneg (gapWord v q))).2
  rw [hd']
  simp only [smul_eq_mul]
  ring

end QuantumCommon
