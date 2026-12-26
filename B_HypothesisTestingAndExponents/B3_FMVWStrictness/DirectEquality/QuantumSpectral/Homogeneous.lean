import QuantumSpectral.GroupWords
import QuantumSpectral.PolyWord

/-! Homogeneous forms and unrestricted tensor test matrices. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality

variable {m n : ℕ}

def Homogeneous (n : ℕ) (f : Space m → ℂ) : Prop :=
  ∃ c : (Fin n → Fin m × Fin m) → ℂ, ∀ Z,
    f Z = ∑ w, c w * ∏ j, Z (w j).1 (w j).2

private def splitWord (m n : ℕ) :
    (Fin n → Fin m × Fin m) ≃ (Fin (m^n) × Fin (m^n)) where
  toFun w := ((tupleEquivPow m n).symm (fun j => (w j).1),
              (tupleEquivPow m n).symm (fun j => (w j).2))
  invFun p := fun j => (tupleEquivPow m n p.1 j, tupleEquivPow m n p.2 j)
  left_inv w := by funext j; simp
  right_inv p := by simp

private theorem eval_split (X : Space (m^n)) (Z : Space m) :
    evalWord n X Z = ∑ w : Fin n → Fin m × Fin m,
      star (X (splitWord m n w).1 (splitWord m n w).2) * ∏ j, Z (w j).1 (w j).2 := by
  have e : evalWord n X Z = ∑ p : Fin (m^n) × Fin (m^n),
      star (X p.1 p.2) * matTensorPow Z n p.1 p.2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [evalWord, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [e, ← (splitWord m n).sum_comp]
  simp only [splitWord, Equiv.coe_fn_mk, matTensorPow_apply_tuple]

theorem homogeneous_iff (f : Space m → ℂ) :
    Homogeneous n f ↔ ∃ X : Space (m^n), ∀ Z : Space m, f Z = evalWord n X Z := by
  constructor
  · rintro ⟨c, hc⟩
    let X : Space (m^n) := Matrix.of fun i j => star (c ((splitWord m n).symm (i,j)))
    refine ⟨X, fun Z => ?_⟩
    rw [hc, eval_split]
    simp only [X, Matrix.of_apply, Prod.mk.eta, Equiv.symm_apply_apply, star_star]
  · rintro ⟨X, h⟩
    exact ⟨fun w => star (X (splitWord m n w).1 (splitWord m n w).2),
      fun Z => (h Z).trans (eval_split X Z)⟩

theorem Homogeneous.poly {f : Space m → ℂ} (h : Homogeneous n f) : Poly f := by
  obtain ⟨X, e⟩ := (homogeneous_iff f).mp h
  rw [funext e]
  exact poly_eval n X

theorem Homogeneous.scale {f : Space m → ℂ} (h : Homogeneous n f) (c : ℂ) (Z : Space m) :
    f (c • Z) = c^n * f Z := by
  obtain ⟨v, e⟩ := h
  rw [e, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

end QuantumSpectral
