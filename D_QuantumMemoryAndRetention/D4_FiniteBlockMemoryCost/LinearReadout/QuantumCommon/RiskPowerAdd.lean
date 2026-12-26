import QuantumCommon.Join

/-! Splitting tensor words and transporting the input of a complete instrument. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker

theorem risk_power_add (F : Type) (n m : ℕ) :
    ∃ e : (Fin (n + m) → F) ≃ ((Fin n → F) × (Fin m → F)),
      ∀ P : Matrix F F ℂ, tensorPowerMat P (n + m) =
        (tensorPowerMat P n ⊗ₖ tensorPowerMat P m).submatrix e e :=
  ⟨splitWord F n m, fun P => tensor_split P n m⟩

theorem risk_reindex {T F G O : Type} [Fintype T] [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G] [Fintype O]
    (e : F ≃ G) (A : T → Matrix O G ℂ) (ha : ∑ t, (A t)ᴴ * A t = 1) :
    ∃ B : T → Matrix O F ℂ, (∑ t, (B t)ᴴ * B t = 1) ∧
      ∀ (P : Matrix G G ℂ) t, B t * P.submatrix e e * (B t)ᴴ = A t * P * (A t)ᴴ := by
  refine ⟨fun t => (A t).submatrix (Equiv.refl O) e, ?_, ?_⟩
  · simp only [conjTranspose_submatrix, submatrix_mul_equiv]
    rw [← submatrix_one_equiv e, ← ha]
    ext i j
    simp only [Matrix.sum_apply, submatrix_apply]
  · intro P t
    simp only [conjTranspose_submatrix, submatrix_mul_equiv, Equiv.coe_refl, submatrix_id_id]

theorem risk_power_join {T F O : Type} [Fintype T] [Fintype F] [DecidableEq F] [Fintype O]
    (n m : ℕ) (A : T → Matrix O ((Fin n → F) × (Fin m → F)) ℂ)
    (ha : ∑ t, (A t)ᴴ * A t = 1) :
    ∃ B : T → Matrix O (Fin (n + m) → F) ℂ, (∑ t, (B t)ᴴ * B t = 1) ∧
      ∀ (P : Matrix F F ℂ) t, B t * tensorPowerMat P (n + m) * (B t)ᴴ =
        A t * (tensorPowerMat P n ⊗ₖ tensorPowerMat P m) * (A t)ᴴ := by
  obtain ⟨e,he⟩ := risk_power_add F n m
  obtain ⟨B,hb,h⟩ := risk_reindex e A ha
  refine ⟨B,hb,?_⟩
  intro P t
  rw [he]
  exact h _ _

end QuantumCommon
