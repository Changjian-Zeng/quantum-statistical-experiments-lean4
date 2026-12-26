import QuantumCommon.GapMoment

/-! Tensor products of two exponential decompositions on independent label sets. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory Real
open scoped Kronecker

variable {I B F G : Type} {u : I → F → ℂ} {v : B → G → ℂ}

/-- Tensor product of the two vectors carried by a pair of labels. -/
def gapProd (u : I → F → ℂ) (v : B → G → ℂ) (i : I × B) (t : F × G) : ℂ :=
  u i.1 t.1 * v i.2 t.2

theorem gap_prod_unit [Fintype F] [Fintype G]
    (hu : ∀ i, ∑ t, ‖u i t‖ ^ 2 = 1) (hv : ∀ j, ∑ t, ‖v j t‖ ^ 2 = 1) (i : I × B) :
    ∑ t, ‖gapProd u v i t‖ ^ 2 = 1 := by
  simp only [Fintype.sum_prod_type, gapProd, norm_mul, mul_pow, ← Finset.mul_sum,
    hv, mul_one, hu]

variable [Fintype I] [Fintype B] {w z : I → ℝ} {a b : B → ℝ}
    {P Q : Matrix F F ℂ} {R S : Matrix G G ℂ}

private theorem gap_prod_atoms (w : I → ℝ) (a : B → ℝ) (u : I → F → ℂ) (v : B → G → ℂ) :
    (∑ i, (w i : ℂ) • vecProj (u i)) ⊗ₖ (∑ j, (a j : ℂ) • vecProj (v j)) =
      ∑ i : I × B, ((w i.1 * a i.2 : ℝ) : ℂ) • vecProj (gapProd u v i) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    vecProj_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, gapProd,
    Complex.ofReal_mul, star_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The same tensor vectors carry both endpoint rows. -/
theorem gap_prod_rows
    (hu0 : P = ∑ i, (w i : ℂ) • vecProj (u i))
    (hu1 : Q = ∑ i, ((w i * exp (z i) : ℝ) : ℂ) • vecProj (u i))
    (hv0 : R = ∑ j, (a j : ℂ) • vecProj (v j))
    (hv1 : S = ∑ j, ((a j * exp (b j) : ℝ) : ℂ) • vecProj (v j)) :
    P ⊗ₖ R = (∑ i : I × B, ((w i.1 * a i.2 : ℝ) : ℂ) • vecProj (gapProd u v i)) ∧
    Q ⊗ₖ S = ∑ i : I × B,
      ((w i.1 * a i.2 * exp (z i.1 + b i.2) : ℝ) : ℂ) • vecProj (gapProd u v i) := by
  rw [hu0, hu1, hv0, hv1, gap_prod_atoms, gap_prod_atoms]
  refine ⟨rfl, Finset.sum_congr rfl fun i _ => ?_⟩
  rw [Real.exp_add, mul_mul_mul_comm (w i.1) (exp (z i.1))]

/-- For a common parameter the tilted total weight factors exactly. -/
theorem gap_prod_tilt (w z : I → ℝ) (a b : B → ℝ) (s : ℝ) :
    ∑ i : I × B, w i.1 * a i.2 * exp (s * (z i.1 + b i.2)) =
      (∑ i, w i * exp (s * z i)) * ∑ j, a j * exp (s * b j) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_add, Real.exp_add]; ring

end QuantumCommon
