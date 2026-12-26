import QuantumCommon.AdaptivePoint
import QuantumCommon.AdaptiveBill

/-! Summing the pointwise comparison over all measurement outcomes. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F I : Type} [Fintype F] [DecidableEq F] [Fintype I] {d : ℕ}
    {P Q : Matrix F F ℂ}

theorem adaptive_columns (x y : Fin d → F → ℂ) (p q : Fin d → ℝ)
    (hP : spectralState x p ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • P)
    (hQ : spectralState y q ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • Q)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (M : I → Matrix F F ℂ) (hm : ∀ l, (M l).PosSemidef)
    (A B r : Fin d → Fin d → I → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (he : ∀ i j, p i*q j ≠ 0 → ∀ l,
      r i j l ≤ 2 * ‖star (x i) ⬝ᵥ (M l *ᵥ y j)‖ ∧
      (testRow M P l * testRow M Q l = 0 → A i j l = 0 ∧ B i j l = 0) ∧
      ∀ z : ℝ, 0 ≤ z →
        (if z * testRow M Q l < testRow M P l then z*q j*B i j l else p i*A i j l) *
          Real.sqrt (testRow M P l * testRow M Q l) =
          r i j l * Real.sqrt (p i*q j) * min (testRow M P l) (z * testRow M Q l)) :
    (∑ i, ∑ j, ∑ l, if p i*q j = 0 then 0 else
      if u * testRow M Q l < testRow M P l then u*q j*B i j l else p i*A i j l) ≤
      4 * (d : ℝ) * readoutRisk (testRow M P) (testRow M Q) u := by
  rw [readoutRisk, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  refine adaptive_bill p q (fun i j => star (x i) ⬝ᵥ (M l *ᵥ y j))
    (fun i j => r i j l) (fun i j => A i j l) (fun i j => B i j l)
    (adaptive_point_nonneg x p hP hp (hm l)) (adaptive_point_nonneg y q hQ hq (hm l)) hu
    (adaptive_point x y p q hP hQ hp hq (hm l)) ?_
  intro i j h
  obtain ⟨hr,hz,ht⟩ := he i j h l
  exact ⟨hr,hz,ht u hu⟩

end QuantumCommon
