import QuantumCommon.WeightWord
import QuantumCommon.WeightProduct
import QuantumCommon.WeightStep

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {ι τ : Type} [Fintype ι] [Fintype τ]

/-- All the extreme weight spaces may be degenerate. The profile also
applies to vectors entangled across the sites and the last register. -/
theorem word_profile {p : ι → ℝ} {d : τ → ℝ}
    {Q : Matrix ι ι ℂ} {B : Matrix τ τ ℂ} {r R : ℝ}
    (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 < d i)
    (hq : Q.PosSemidef) (hb : B.PosDef) (hr : 1 < r)
    (hm : maximalRatio p Q r) (hm' : maximalRatio d B R) (n : ℕ) :
    let g := letterWeights p d n
    let A := tensorPowerMat Q n ⊗ₖ B
    maximalRatio g A (r^n * R) ∧
      weightProfile n r g A (weightMask g A (r^n * R)) := by
  classical
  dsimp only
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    refine ⟨max_ratio_empty p Q hm',weight_profile_base ?_⟩
    have e : tensorPowerMat Q 0 = 1 := by
      ext i j
      rw [Subsingleton.elim i j]
      simp [tensorPowerMat_apply]
    rw [e]
    exact Matrix.PosDef.one.kronecker hb
  | succ n ih =>
    let e := splitFirst ι τ n
    have md := weight_max_product hp (letterWeights_pos hp hd n) hm ih.1
    rw [pow_succ', mul_assoc]
    constructor
    · apply weight_max_transport e
      unfold e
      rw [wordProduct_succ,letterWeights_succ]
      exact md.1
    · apply weight_profile_transport e
      have hE {α β : Type} (u : α ≃ β) (w : β → ℝ) (A : Matrix β β ℂ) (t : ℝ) :
          (weightMask w A t).submatrix u u =
          weightMask (w ∘ u) (A.submatrix u u) t := rfl
      unfold e
      rw [hE,wordProduct_succ,letterWeights_succ,md.2]
      exact weight_step_psd hp (letterWeights_pos hp hd n) hq
        ((tensorPowerMat_posSemidef hq n).kronecker hb.posSemidef) hr hm ih.2

end QuantumCommon
