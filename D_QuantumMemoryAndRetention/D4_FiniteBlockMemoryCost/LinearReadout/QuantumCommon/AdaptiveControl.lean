import QuantumCommon.AdaptiveSides
import QuantumCommon.AdaptiveTest

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable [Fintype F] [DecidableEq F]

/-- Both estimates use the same set of cells, chosen before the measurement. -/
theorem adaptive_control (x y : Fin d → F → ℂ)
    (hx : ∑ i, vecProj (x i) = 1) (hy : ∑ i, vecProj (y i) = 1)
    (nx : ∀ i, ∑ t, ‖x i t‖ ^ 2 = 1) (ny : ∀ i, ∑ t, ‖y i t‖ ^ 2 = 1)
    (hpos : 0 < d) [DecidableRel (crossSparse (overlapSquares x y) (4096*(d:ℝ)))] :
    let m := overlapSquares x y
    let W := crossSparse m (4096*(d:ℝ))
    (∑ i, ∑ j, if W i j then m i j else 0) ≤ 1/2048 ∧
    ∃ r s : Fin d → Fin d, (∀ i j, W i j ↔ j < r i) ∧ (∀ i j, W i j ↔ i < s j) ∧
    ∀ (p q : Fin d → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) → Antitone p → Antitone q →
      ∀ (I : Type) [Fintype I] (M : I → Matrix F F ℂ), (∀ i, (M i).PosSemidef) →
      ∑ i, M i = 1 → ∀ u : ℝ, 0 ≤ u →
      let b := 8192*(d:ℝ)*readoutRisk (testRow M (spectralState x p)) (testRow M (spectralState y q)) u
      (∑ i, min (p i) (u*q (r i))) ≤ b ∧ (∑ j, min (p (s j)) (u*q j)) ≤ b := by
  intro m W
  have hm : ∀ i j, 0 ≤ m i j := fun _ _ => sq_nonneg _
  have hc : 0 < 4096*(d:ℝ) := by positivity
  obtain ⟨r,s,hr,hs⟩ := adaptive_sides x y hx hy nx ny _ hc (by linarith)
  refine ⟨?_,r,s,hr,hs,?_⟩
  · apply le_of_mul_le_mul_left _ hc
    exact le_trans (adaptive_union m _ hm hc) (by nlinarith)
  · intro p q hp hq hd he I inst M hm' hs' u hu b
    have h := adaptive_two_sums m _ p (fun j => u*q j) r s hm hc hp
      (fun j => mul_nonneg hu (hq j)) hd
      (fun i j h => mul_le_mul_of_nonneg_left (he h) hu) hr hs
    have hh := mul_le_mul_of_nonneg_left (adaptive_test x y p q hx hy hp hq M hm' hs' u hu) hc.le
    have hb : 4096*(d:ℝ) * (∑ i, ∑ j, min (p i) (u*q j) * m i j) ≤ b :=
      le_trans hh (by unfold b; exact le_of_eq (by ring))
    exact ⟨h.1.trans hb,h.2.trans hb⟩

end QuantumCommon
