import QuantumSynergy.FrameData

namespace QuantumSynergy
open MultiHypCatalysis Matrix

variable {h n m d : ℕ}

private theorem rat_mul (A : Matrix (Fin d) (Fin n) ℂ) (B : Matrix (Fin n) (Fin m) ℂ)
    (ha : RatMat A) (hb : RatMat B) : RatMat (A * B) := by
  intro i j
  choose x hx using ha i
  choose y hy using fun k => hb k j
  refine ⟨∑ k, x k * y k, ?_⟩
  simp only [Matrix.mul_apply, hx, hy, Rat.cast_sum, Rat.cast_mul]

private theorem rat_adjoint (A : Matrix (Fin d) (Fin n) ℂ) (ha : RatMat A) : RatMat Aᴴ := by
  intro i j
  obtain ⟨r, hr⟩ := ha j i
  exact ⟨r, by simp [Matrix.conjTranspose_apply, hr]⟩

private theorem rat_scale (c : ℝ) (A : Matrix (Fin d) (Fin n) ℂ)
    (hc : ∃ r : ℚ, c = (r : ℝ)) (ha : RatMat A) : RatMat ((c : ℂ) • A) := by
  obtain ⟨r, rfl⟩ := hc
  intro i j
  obtain ⟨q, hq⟩ := ha i j
  exact ⟨r * q, by simp [Matrix.smul_apply, hq]⟩

theorem rect_rational {h n d : ℕ} (W : Matrix (Fin d) (Fin n) ℂ)
    (P : Fin h → Matrix (Fin n) (Fin n) ℂ) (c : Fin h → ℝ)
    (hw : RatMat W) (hp : ∀ i, RatMat (P i)) (hc : ∀ i, ∃ q : ℚ, c i = (q : ℝ)) :
    RatExp (RectExp W P c) :=
  fun i => rat_scale _ _ (hc i) (rat_mul _ _ (rat_mul W _ hw (hp i)) (rat_adjoint W hw))

private theorem rat_blocks (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (ha : RatMat A) (hb : RatMat B) : RatMat (blockDiagMat A B) := by
  intro i j
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
  cases u <;> cases v
  · simpa [blockDiagMat] using ha _ _
  · exact ⟨0, by simp [blockDiagMat]⟩
  · exact ⟨0, by simp [blockDiagMat]⟩
  · simpa [blockDiagMat] using hb _ _

theorem rational_sum {X : Experiment h d} {Y : Experiment h n}
    (hx : RatExp X) (hy : RatExp Y) : RatExp (expDirectSum X Y) := by
  have half : ∃ r : ℚ, (1 / 2 : ℝ) = (r : ℝ) := ⟨1/2, by norm_num⟩
  exact fun i => rat_blocks _ _ (rat_scale _ _ half (hx i)) (rat_scale _ _ half (hy i))

end QuantumSynergy
