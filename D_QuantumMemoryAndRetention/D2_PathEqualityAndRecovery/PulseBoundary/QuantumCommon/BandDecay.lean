import QuantumCommon.BandLaw
import QuantumCommon.WaveEvidence

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F I S : Type} [Fintype F] [DecidableEq F] [Fintype I] [Fintype S]
    {W Z : Matrix F F ℂ} {X Y : F → ℝ} {u v : I → F → ℂ} {π : I → S}
    {t w G H A E α κ δ p ε a D : ℝ} {n m N R : ℕ}

def bandBounds (W : Matrix F F ℂ) (X : F → ℝ) (u : I → F → ℂ) (π : I → S)
    (t : ℝ) (N : ℕ) (H A E G : ℝ) : Prop :=
  (∑ i, waveNorm (u i)^2 ≤ H^2) ∧
  (∑ i, waveNorm (u i - waveBelow W X (t+N) *ᵥ u i)^2 ≤ E^2) ∧
  ∀ l < N+1, ∀ g : S → ℝ, (∀ j, g j ∈ Set.Icc (0:ℝ) 1) → ∑ j, g j ≤ G →
    ∑ i, g (π i) * waveNorm (waveSlice W X t (t+N) l *ᵥ u i)^2 ≤
      (A * Real.exp (-(l:ℝ)/2))^2

theorem band_decay (hw : Wᴴ * W = 1) (h : bandLaw W X u π t n m p ε)
    (ht : ∑ i, waveNorm (u i)^2 ≤ H^2)
    (ha : H^2 ≤ A^2) (he : 0 ≤ ε) (hs : bandScale n m p t ε G N ≤ A^2)
    (hf : bandCost n m p t ε (Fintype.card S) N ≤ E^2) :
    bandBounds W X u π t N H A E G := by
  refine ⟨ht,?_,?_⟩
  · have h' := (h (fun _ => 1) N _ (fun _ => ⟨zero_le_one,le_rfl⟩)
      (by simp : ∑ _ : S, (1:ℝ) ≤ Fintype.card S)).trans hf
    simpa only [one_mul, Matrix.sub_mulVec, Matrix.one_mulVec] using h'
  intro l hl g hg hgA
  cases l with
  | zero =>
    simp only [Nat.cast_zero,neg_zero,zero_div,Real.exp_zero,mul_one]
    refine le_trans ?_ (ht.trans ha)
    refine Finset.sum_le_sum fun i _ => ?_
    exact (mul_le_of_le_one_left (sq_nonneg _) (hg (π i)).2).trans
      (wave_slice_zero W X hw _ _ _)
  | succ l =>
    refine le_trans ?_ ((h g l G hg hgA).trans
      (band_cost_decay he hs l (by exact_mod_cast (show l ≤ N by omega))))
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (wave_slice_tail W X hw _ _ l _) (hg (π i)).1

end QuantumCommon
