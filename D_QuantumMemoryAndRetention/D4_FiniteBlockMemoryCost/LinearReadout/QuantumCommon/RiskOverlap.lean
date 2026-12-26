import QuantumCommon.TrianglePrefix
import QuantumCommon.PrefixOrder
import QuantumCommon.SignedTest

/-! Prefix overlaps under two lower triangular maps. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] {d : ℕ}

private theorem risk_trace_mono [DecidableEq F] {A B C : Matrix F F ℂ}
    (ha : A.PosSemidef) (h : B ≤ C) :
    (A * B).trace.re ≤ (A * C).trace.re := by
  have hp := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)
  have hh := (Complex.le_def.mp (positive_trace_product ha hp).1).1
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, Complex.zero_re] at hh
  exact sub_nonneg.mp hh

private theorem risk_prefix (x : Fin d → F → ℂ) (L : Matrix (Fin d) (Fin d) ℂ)
    {α : ℝ} (hL : Lᴴ * L ≤ (α : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hl : ∀ i j, i < j → L i j = 0) (i : Fin d) :
    prefixEffect (((Matrix.of x)ᵀ * Lᴴ)ᵀ) i ≤ (α : ℂ) • prefixEffect x i := by
  have h := triangle_prefix (Matrix.of x)ᵀ L hL hl i
  have hi : Finset.Iic i = Finset.univ.filter fun j => j ≤ i := by ext; simp
  simp only [prefixEffect, hi, Finset.sum_filter, Matrix.transpose_transpose] at h ⊢
  exact h

private theorem risk_overlap_entry (x y : Fin d → F → ℂ)
    (L R : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    (L * (((Matrix.of x)ᵀ)ᴴ * (Matrix.of y)ᵀ) * Rᴴ) i j =
      star ((((Matrix.of x)ᵀ * Lᴴ)ᵀ) i) ⬝ᵥ (((Matrix.of y)ᵀ * Rᴴ)ᵀ) j := by
  have he : ((Matrix.of x)ᵀ * Lᴴ)ᴴ * ((Matrix.of y)ᵀ * Rᴴ) =
      L * (((Matrix.of x)ᵀ)ᴴ * (Matrix.of y)ᵀ) * Rᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  exact congrArg (fun N : Matrix (Fin d) (Fin d) ℂ => N i j) he.symm

theorem risk_overlap [DecidableEq F] (x y : Fin d → F → ℂ) {τ α : ℝ}
    (L R D : Matrix (Fin d) (Fin d) ℂ)
    (hτ : τ^2 = 1 / (4096 * (d : ℝ))) (ha : 0 ≤ α) (hb : α ≤ 2)
    (hL : Lᴴ * L ≤ (α : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hR : Rᴴ * R ≤ (α : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hl : ∀ i j, i < j → L i j = 0) (hr : ∀ i j, i < j → R i j = 0)
    (hD : D = L * (((Matrix.of x)ᵀ)ᴴ * (Matrix.of y)ᵀ) * Rᴴ)
    (i j : Fin d) (hw : weakPrefix x y τ i j) :
    ∑ k ∈ Finset.Iic i, ∑ l ∈ Finset.Iic j, ‖D k l‖^2 ≤ 4 / (4096 * (d : ℝ)) := by
  let u := ((Matrix.of x)ᵀ * Lᴴ)ᵀ
  let v := ((Matrix.of y)ᵀ * Rᴴ)ᵀ
  have hp (z : Fin d → F → ℂ) (k : Fin d) : (prefixEffect z k).PosSemidef :=
    Matrix.posSemidef_sum _ fun _ _ => vecProj_posSemidef _
  have h₁ := risk_trace_mono (hp u i) (risk_prefix y R hR hr j)
  have h₂ := risk_trace_mono (hp y j) (risk_prefix x L hL hl i)
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, trace_mul_comm (prefixEffect u i) (prefixEffect y j)] at h₁
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, trace_mul_comm (prefixEffect y j) (prefixEffect x i)] at h₂
  unfold weakPrefix at hw
  rw [← prefix_trace] at hw
  simp only [hD, risk_overlap_entry x y L R]
  rw [← prefix_trace u v i j]
  calc
    _ ≤ α * (α * (prefixEffect x i * prefixEffect y j).trace.re) :=
      h₁.trans (mul_le_mul_of_nonneg_left h₂ ha)
    _ ≤ α * (α * τ^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw.le ha) ha
    _ ≤ 2 * (2 * τ^2) := by gcongr
    _ = 4 / (4096 * (d : ℝ)) := by rw [hτ]; ring

end QuantumCommon


