import QuantumCommon.TrianglePrefix
import QuantumCommon.TriangleGram
import QuantumCommon.TriangleWeights

/-! Weighted comparison for arbitrary columns and decreasing spectral weights. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {F : Type} {d : ℕ}

private theorem triangle_atomic (v : Fin d → F → ℂ) (p w : Fin d → ℝ)
    (hw : ∀ i, (∑ j, if i ≤ j then w j else 0) = p i) :
    (∑ i, (p i:ℂ) • vecProj (v i)) =
      ∑ k, (w k:ℂ) • (∑ i, if i ≤ k then vecProj (v i) else 0) := by
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hw i, Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : i ≤ k <;> simp [h]

variable [Fintype F]

theorem triangle_weighted_direct (X : Matrix F (Fin d) ℂ) (L : Matrix (Fin d) (Fin d) ℂ)
    (p : Fin d → ℝ) {α : ℝ}
    (hL : Lᴴ * L ≤ (α:ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (ht : ∀ i j, i < j → L i j = 0) (hp : ∀ i, 0 ≤ p i) (hs : Antitone p) :
    (∑ i, (p i:ℂ) • vecProj ((X * Lᴴ)ᵀ i)) ≤
      (α:ℂ) • ∑ i, (p i:ℂ) • vecProj (Xᵀ i) := by
  obtain ⟨w,hw,he⟩ := triangle_weights p hp hs
  rw [triangle_atomic (fun i => (X * Lᴴ)ᵀ i) p w he, triangle_atomic (fun i => Xᵀ i) p w he, Finset.smul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [smul_comm (α:ℂ) (w k:ℂ), ← sub_nonneg, ← smul_sub]
  exact ((Matrix.nonneg_iff_posSemidef.mp
    (sub_nonneg.mpr (triangle_prefix X L hL ht k))).smul (by exact_mod_cast hw k)).nonneg

theorem triangle_weighted (X : Matrix F (Fin d) ℂ) (L : Matrix (Fin d) (Fin d) ℂ)
    (p : Fin d → ℝ) {α : ℝ} (hα : 0 < α)
    (hL : L * Lᴴ ≤ (α:ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (ht : ∀ i j, i < j → L i j = 0) (hp : ∀ i, 0 ≤ p i) (hs : Antitone p) :
    (∑ i, (p i:ℂ) • vecProj ((X * Lᴴ)ᵀ i)) ≤
      (α:ℂ) • ∑ i, (p i:ℂ) • vecProj (Xᵀ i) :=
  triangle_weighted_direct X L p (triangle_gram hα hL) ht hp hs

end QuantumCommon
