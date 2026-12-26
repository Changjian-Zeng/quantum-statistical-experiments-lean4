import PairedAction
import PairedColumns
import GramPreparation

noncomputable section
namespace PairedTransfer
open InnerProductSpace Module ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder
set_option maxHeartbeats 1200000

variable {I J D H E : Type} [Fintype I] [Fintype J] [Fintype D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

open GramPreparation GroupSampling

abbrev Indices (D I J H E : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  (D ⊕ (I × Fin (finrank ℂ E)) ⊕ (J × Fin (finrank ℂ E))) ⊕ Fin (finrank ℂ H)

theorem paired_transfer {k : ℕ} {u : I → H} {v : J → H}
    {A : D → I → E} {B : D → J → E}
    {w : I → ℝ} {s : J → ℝ} {Y Z : E →L[ℂ] E}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (ha : SideBound A 1) (hb : SideBound B 1)
    (cross : ∀ i j, ∑ d, ⟪A d i,B d j⟫_ℂ = ⟪u i,v j⟫_ℂ)
    (width : ∀ d, imageWidth (A d) (B d) ≤ k)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ j, 0 ≤ s j)
    (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (ty : LinearMap.trace ℂ E Y.toLinearMap = 1) (tz : LinearMap.trace ℂ E Z.toLinearMap = 1)
    (ly : columnOutput A w ≤ ((∑ i, w i : ℝ) : ℂ) • Y)
    (lz : columnOutput B s ≤ ((∑ j, s j : ℝ) : ℂ) • Z) :
    ∃ K : Indices D I J H E → H →L[ℂ] E,
      (∀ z, finrank ℂ (LinearMap.range (K z).toLinearMap) ≤ max 1 k) ∧
      (∑ z, (adjoint (K z)).comp (K z) = 1) ∧
      (∀ S, LinearMap.trace ℂ E (PairedTransfer.send K S).toLinearMap =
        LinearMap.trace ℂ H S.toLinearMap) ∧
      PairedTransfer.send K (mixture u w) = ((∑ i, w i : ℝ) : ℂ) • Y ∧
      PairedTransfer.send K (mixture v s) = ((∑ j, s j : ℝ) : ℂ) • Z := by
  obtain ⟨p, hp, left⟩ := gram_preparation ha hw hy ty ly
  obtain ⟨q, hq, right⟩ := gram_preparation hb hs hz tz lz
  obtain ⟨K, rk, complete, outL, outR⟩ :=
    PairedColumns.paired_columns hu hv ha hb cross width hp hq
  refine ⟨K, rk, complete, send_trace K complete, ?_, ?_⟩
  · rw [send_mixture]
    simp_rw [outL]
    exact left
  · rw [send_mixture]
    simp_rw [outR]
    exact right

end PairedTransfer
