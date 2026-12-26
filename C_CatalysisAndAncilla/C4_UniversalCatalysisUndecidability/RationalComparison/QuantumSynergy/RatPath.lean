import QuantumSynergy.RatPathBase
import QuantumSynergy.FrameTransfer
import QuantumSynergy.Language
import QuantumSynergy.LDL

namespace QuantumSynergy
open MultiHypCatalysis Matrix

private theorem path_gram_rational (n : ℕ) : RatMat ((pathGramReal n).map Complex.ofReal) := by
  intro i j
  simp only [Matrix.map_apply, pathGramReal, Matrix.of_apply]
  split_ifs
  · exact ⟨1, by norm_num⟩
  · exact ⟨1/4, by norm_num⟩
  · exact ⟨0, by norm_num⟩

private theorem color_rational {n : ℕ} (color : Fin n → Fin 6) (i : Fin 6) :
    RatMat (colorDiagProj color i) := by
  intro j k
  rw [colorDiagProj, Matrix.diagonal_apply]
  split_ifs
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩

private theorem color_positive {n : ℕ} (color : Fin n → Fin 6) (i : Fin 6) :
    IsPSD (colorDiagProj color i) := by
  have idempotent : colorDiagProj color i * (colorDiagProj color i)ᴴ = colorDiagProj color i := by
    have herm : (colorDiagProj color i)ᴴ = colorDiagProj color i := by
      ext p q
      by_cases h : p = q
      · subst q
        simp [colorDiagProj, Matrix.conjTranspose_apply]
      · simp [colorDiagProj, Matrix.conjTranspose_apply, h, Ne.symm h]
    rw [herm, colorDiagProj, Matrix.diagonal_mul_diagonal]
    congr 1
    funext p
    by_cases h : color p = i <;> simp [h]
  have pos := isPSD_mul_conjTranspose (colorDiagProj color i)
  rwa [idempotent] at pos

private theorem marker_rational : RatExp (missingOneMarkerExp 6) := by
  intro i j k
  rw [missingOneMarkerExp, Matrix.diagonal_apply]
  by_cases hj : j = k
  · subst k
    by_cases hi : j = i
    · exact ⟨0, by simp [missingOneMarkerWeight, hi]⟩
    · exact ⟨1/5, by norm_num [missingOneMarkerWeight, hi]⟩
  · exact ⟨0, by simp [hj]⟩

theorem rational_path (n : ℕ) (color : Fin n → Fin 6) (onto : ∀ i, ∃ p, color p = i) :
    ∃ J : Experiment 6 (4*n+6), RatExp J ∧ IsPairwiseNonOrthogonal J ∧
      SameWords J (expDirectSum (pathColorExp color) (missingOneMarkerExp 6)) := by
  obtain ⟨p, _⟩ := onto 0
  have hn : 0 < n := Nat.zero_lt_of_lt p.isLt
  have hd : 0 < 4*n := Nat.mul_pos (by decide) hn
  obtain ⟨W, rat, gram⟩ := rational_frame _ (isPD_pathGram n) (path_gram_rational n)
  let c (i : Fin 6) : ℝ := 1 / (colorCount color i : ℝ)
  have hc (i : Fin 6) : 0 ≤ c i := by unfold c; positivity
  have rc (i : Fin 6) : ∃ r : ℚ, c i = (r : ℝ) :=
    ⟨1 / (colorCount color i : ℚ), by simp [c]⟩
  obtain ⟨valid, same, _⟩ := rect_transfer (isPD_pathGram n) (colorDiagProj color) c W hd hn
    gram (color_positive color) hc (isValidExperiment_pathColorExp color onto)
  exact ⟨expDirectSum (RectExp W (colorDiagProj color) c) (missingOneMarkerExp 6),
    rational_sum (rect_rational W _ c rat (color_rational color) rc) marker_rational,
    isPairwiseNonOrthogonal_expDirectSum_right valid
      (isPairwiseNonOrthogonal_missingOneMarkerExp (by decide)),
    same_sum same (fun _ => Iff.rfl) hd hn⟩

end QuantumSynergy
