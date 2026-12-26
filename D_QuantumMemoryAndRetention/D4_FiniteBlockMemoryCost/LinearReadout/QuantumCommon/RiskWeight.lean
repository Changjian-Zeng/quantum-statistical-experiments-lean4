import QuantumCommon.RiskCap
import QuantumCommon.RiskOverlap

/-! Uniform bounds for the selected weights in every row and column. -/
noncomputable section
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] [DecidableEq F] {d : ℕ}

theorem risk_weight_sixteenth (x y : Fin d → F → ℂ) {τ α : ℝ}
    [DecidableRel (weakPrefix x y τ)] (L R D : Matrix (Fin d) (Fin d) ℂ)
    (hτ : τ^2 = 1 / (4096 * (d : ℝ))) (ha : 0 ≤ α) (hb : α ≤ 2)
    (hL : Lᴴ * L ≤ (α : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hR : Rᴴ * R ≤ (α : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hl : ∀ i j, i < j → L i j = 0) (hr : ∀ i j, i < j → R i j = 0)
    (hD : D = L * (((Matrix.of x)ᵀ)ᴴ * (Matrix.of y)ᵀ) * Rᴴ) :
    (∀ i, (∑ j, if weakPrefix x y τ i j then riskWeight D i j else 0) ≤ 1/16) ∧
    (∀ j, (∑ i, if weakPrefix x y τ i j then riskWeight D i j else 0) ≤ 1/16) := by
  have h := risk_overlap x y L R D hτ ha hb hL hR hl hr hD
  constructor
  · intro i
    refine risk_cap (fun j => ‖D i j‖) (weakPrefix x y τ i) (Nat.zero_lt_of_lt i.isLt) ?_
    intro j hw
    refine le_trans ?_ (h i j hw)
    exact Finset.single_le_sum (f := fun k => ∑ l ∈ Finset.Iic j, ‖D k l‖^2)
      (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _)
      (Finset.mem_Iic.mpr (le_refl i))
  · intro j
    refine risk_cap (fun i => ‖D i j‖) (fun i => weakPrefix x y τ i j)
      (Nat.zero_lt_of_lt j.isLt) ?_
    intro i hw
    refine le_trans ?_ (h i j hw)
    exact Finset.sum_le_sum fun k _ =>
      Finset.single_le_sum (f := fun l => ‖D k l‖^2)
        (fun l _ => sq_nonneg _) (Finset.mem_Iic.mpr (le_refl j))

theorem risk_weight (x y : Fin d → F → ℂ) {τ α : ℝ}
    [DecidableRel (weakPrefix x y τ)] (L R D : Matrix (Fin d) (Fin d) ℂ)
    (hτ : τ^2 = 1 / (4096 * (d : ℝ))) (ha : 0 ≤ α) (hb : α ≤ 2)
    (hL : Lᴴ * L ≤ (α : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hR : Rᴴ * R ≤ (α : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hl : ∀ i j, i < j → L i j = 0) (hr : ∀ i j, i < j → R i j = 0)
    (hD : D = L * (((Matrix.of x)ᵀ)ᴴ * (Matrix.of y)ᵀ) * Rᴴ) :
    (∀ i, (∑ j, if weakPrefix x y τ i j then riskWeight D i j else 0) ≤ 3/32) ∧
    (∀ j, (∑ i, if weakPrefix x y τ i j then riskWeight D i j else 0) ≤ 3/32) := by
  obtain ⟨hi,hj⟩ := risk_weight_sixteenth x y L R D hτ ha hb hL hR hl hr hD
  exact ⟨fun i => (hi i).trans (by norm_num), fun j => (hj j).trans (by norm_num)⟩

end QuantumCommon

