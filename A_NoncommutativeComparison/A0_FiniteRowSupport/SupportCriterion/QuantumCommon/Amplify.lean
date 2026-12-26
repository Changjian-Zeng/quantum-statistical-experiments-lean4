import QuantumCommon.EffectTensor
import QuantumCommon.SignedBase

/-! An exact recurrence for eliminating the negative effect. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder MatrixOrder

def stepWord (ι : Type) (n : ℕ) : (Fin (n+1) → ι) ≃ ι × (Fin n → ι) :=
  (Fin.consEquiv (fun _ : Fin (n+1) => ι)).symm

theorem step_tensor {ι : Type} (A : Matrix ι ι ℂ) (n : ℕ) :
    tensorPowerMat A (n+1) = (A ⊗ₖ tensorPowerMat A n).submatrix
      (stepWord ι n) (stepWord ι n) := by
  ext x y
  rw [tensorPowerMat_apply, Fin.prod_univ_succ]
  rfl

section
variable {ι β : Type} [DecidableEq ι] [DecidableEq β]

theorem remainder_step (G : Matrix ι ι ℂ) (D : Matrix β β ℂ) :
    G ⊗ₖ (1-D) + (1-G) ⊗ₖ (1 : Matrix β β ℂ) = 1 - G ⊗ₖ D := by
  conv => rhs; lhs; rw [← one_kronecker_one (α := ℂ) (m := ι) (n := β)]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, kronecker_apply]
  ring

theorem amplified_step (G : Matrix ι ι ℂ) (D : Matrix β β ℂ) (l n : ℕ) :
    G ⊗ₖ ((n : ℂ) • D + (l : ℂ) • (1-D)) +
    (G + (l : ℂ) • (1-G)) ⊗ₖ D +
    ((l : ℂ) • (1-G)) ⊗ₖ (1-D) =
    ((n+1 : ℕ) : ℂ) • (G ⊗ₖ D) + (l : ℂ) • (1 - G ⊗ₖ D) := by
  rw [← remainder_step]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, kronecker_apply, Matrix.smul_apply,
    smul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring
end

variable {ι ο τ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο]
  {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ} {G : Matrix ι ι ℂ} {l : ℕ}

/-- The remainder and weighted effect are both realizable. No branch of a
trace-decreasing map is silently discarded. -/
theorem amplified_effects (hg : G.PosSemidef) (hf : Realized X Y (1-G))
    (hp : Realized X Y (G + (l : ℂ) • (1-G))) (n : ℕ) :
    Realized (fun i => tensorPowerMat (X i) n) Y (1 - tensorPowerMat G n) ∧
    Realized (fun i => tensorPowerMat (X i) n) Y
      ((n : ℂ) • tensorPowerMat G n + (l : ℂ) • (1 - tensorPowerMat G n)) := by
  induction n with
  | zero =>
    have hz : tensorPowerMat G 0 = 1 := by
      ext x y
      have eq : x = y := funext fun i => Fin.elim0 i
      simp [eq, tensorPowerMat_apply, Matrix.one_apply]
    simp only [hz, sub_self, Nat.cast_zero, zero_smul, smul_zero, add_zero]
    exact ⟨Realized.zero _ _, Realized.zero _ _⟩
  | succ n ih =>
    let Z := fun i => tensorPowerMat (X i) n
    have h1 := realized_tensor_left ih.1 X hg
    have h2 := realized_tensor_right hf Z (Matrix.PosSemidef.one (n := Fin n → ι) (R := ℂ))
    have h3 := realized_tensor_left ih.2 X hg
    have h4 := realized_tensor_right hp Z (tensorPowerMat_posSemidef hg n)
    have hc : Realized X Y ((l : ℂ) • (1-G)) := by
      simpa using hf.scale (Nat.cast_nonneg l : (0:ℝ) ≤ l)
    have h5 := realized_tensor_right hc Z ih.1.psd
    have hr := h1.add h2
    have hs := (h3.add h4).add h5
    rw [remainder_step] at hr
    rw [amplified_step] at hs
    have hr' := realized_reindex hr (stepWord ι n)
    have hs' := realized_reindex hs (stepWord ι n)
    let e := stepWord ι n
    have sub (A B : Matrix (ι × (Fin n → ι)) (ι × (Fin n → ι)) ℂ) :
        (A-B).submatrix (stepWord ι n) (stepWord ι n) = A.submatrix e e - B.submatrix e e := rfl
    have add (A B : Matrix (ι × (Fin n → ι)) (ι × (Fin n → ι)) ℂ) :
        (A+B).submatrix (stepWord ι n) (stepWord ι n) = A.submatrix e e + B.submatrix e e := rfl
    have sm (c : ℂ) (A : Matrix (ι × (Fin n → ι)) (ι × (Fin n → ι)) ℂ) :
        (c • A).submatrix (stepWord ι n) (stepWord ι n) = c • A.submatrix e e := rfl
    simp only [step_tensor, sub, add, sm, e, submatrix_one_equiv] at hr' hs' ⊢
    exact ⟨hr',hs'⟩

theorem amplified_identity (hl : 0 < l) (hg : G.PosSemidef) (hf : Realized X Y (1-G))
    (hp : Realized X Y (G + (l : ℂ) • (1-G))) :
    Realized (fun i => tensorPowerMat (X i) l) Y 1 := by
  have h := (amplified_effects hg hf hp l).2
  rw [← smul_add, add_sub_cancel] at h
  have h' := h.scale (show (0:ℝ) ≤ (l : ℝ)⁻¹ by positivity)
  have hn : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simpa only [Complex.ofReal_inv, Complex.ofReal_natCast, inv_smul_smul₀ hn] using h'

end QuantumCommon
