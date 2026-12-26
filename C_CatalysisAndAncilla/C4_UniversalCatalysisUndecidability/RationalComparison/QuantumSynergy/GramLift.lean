import QuantumSynergy.LDL
import QuantumSynergy.RationalSix
import QuantumSynergy.FrameTransfer

namespace QuantumSynergy
open MultiHypCatalysis Matrix
variable {d e s : ℕ}

def Represents (L : Experiment 6 d) (K : Experiment 6 e) : Prop :=
  RatExp L ∧ IsPairwiseNonOrthogonal L ∧ SameWords L K

theorem block_positive (s : ℕ) (i : Fin 6) : IsPSD (sixBlockProj s i) := by
  have hP_psd : IsPSD (sixBlockProj s i) := by
    refine ⟨?_, fun v => ?_⟩
    · ext a b
      by_cases hab : a = b
      · subst hab; simp [sixBlockProj, conjTranspose_apply]
      · simp [sixBlockProj, conjTranspose_apply, Matrix.diagonal_apply_ne _ hab,
          Matrix.diagonal_apply_ne _ (Ne.symm hab)]
    · simp only [sixBlockProj, vecQuad, mulVec, dotProduct, Matrix.diagonal_apply,
        Pi.star_apply, RCLike.star_def, Complex.re_sum]
      refine Finset.sum_nonneg fun idx _ => ?_
      rw [Finset.sum_eq_single idx]
      · by_cases hc : ((sixBlockEquiv s).symm idx).1 = i
        · simp only [↓reduceIte, hc, one_mul]
          rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
          exact Complex.normSq_nonneg (v idx)
        · simp [hc]
      · intro q _ hq; simp [hq.symm]
      · intro h; exact False.elim (h (Finset.mem_univ idx))
  exact hP_psd

theorem block_language (hs : 1 ≤ s) (g : Fin s → SOGroup 6 ℝ) (T : SOGroup 6 ℝ)
    (W : Matrix (Fin d) (Fin (144*s+10)) ℂ) (hd : 0 < d)
    (eq : Wᴴ * W = (sixBlockGramReal g T).map Complex.ofReal) :
    let L := RectExp W (sixBlockProj s) (fun i => (1 : ℝ) / blockDim s i)
    IsPairwiseNonOrthogonal L ∧ SameWords L (sixBlockExp hs g T) := by
  have valid := isPairwiseNonOrthogonal_sixBlockExp hs g T
  obtain ⟨_,lang,faith⟩ := rect_transfer (isPD_sixBlockGram hs g T) (sixBlockProj s)
    (fun i => (1 : ℝ) / blockDim s i) W hd (by omega) eq (block_positive s)
    (fun i => by positivity) valid.2.1
  exact ⟨faith valid,lang⟩

end QuantumSynergy
