import CompleteReturn

noncomputable section
namespace LieMemory
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem reciprocal_bounds {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {W : Space d} (lo : a • (1 : Space d) ≤ W) (up : W ≤ b • (1 : Space d)) :
    b⁻¹ • (1 : Space d) ≤ W⁻¹ ∧ W⁻¹ ≤ a⁻¹ • (1 : Space d) := by
  let S (x : ℝ) (hx : 0 < x) : (Space d)ˣ :=
    ⟨x • (1 : Space d),x⁻¹ • (1 : Space d),by
      rw [Matrix.smul_mul,Matrix.one_mul,smul_smul,mul_inv_cancel₀ hx.ne',one_smul],by
      rw [Matrix.smul_mul,Matrix.one_mul,smul_smul,inv_mul_cancel₀ hx.ne',one_smul]⟩
  have sa : IsStrictlyPositive (a • (1 : Space d)) :=
    ⟨smul_nonneg ha.le zero_le_one,(S a ha).isUnit⟩
  have sw := sa.of_le lo
  let V := sw.isUnit.unit
  have ev : (↑V⁻¹ : Space d) = W⁻¹ := Matrix.coe_units_inv V
  rw [← ev]
  exact ⟨CStarAlgebra.inv_le_inv (a := V) (b := S b hb) sw.nonneg up,
    CStarAlgebra.inv_le_inv (a := S a ha) (b := V) sa.nonneg lo⟩

theorem reciprocal_measurable {d : ℕ} {P : ℝ → Space d} (hm : Measurable P)
    (hp : ∀ u, (P u).PosDef) : Measurable (fun u => (P u)⁻¹) := by
  have hd : Measurable (fun u => (P u).det) :=
    (continuous_id.matrix_det (n := Fin d) (R := ℂ)).measurable.comp hm
  have hc : Measurable (fun u => (P u).adjugate) :=
    (continuous_id.matrix_adjugate (n := Fin d) (R := ℂ)).measurable.comp hm
  have eq (u) : (P u)⁻¹ = (P u).det⁻¹ • (P u).adjugate := by
    have h := (Matrix.isUnit_iff_isUnit_det (P u)).mp (hp u).isUnit
    rw [Matrix.nonsing_inv_apply _ h]
    simp
  simp only [eq]
  exact hd.inv.smul hc

end LieMemory
