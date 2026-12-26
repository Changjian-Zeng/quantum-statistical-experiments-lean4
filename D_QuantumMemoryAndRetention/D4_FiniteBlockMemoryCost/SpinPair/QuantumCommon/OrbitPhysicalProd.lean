import QuantumCommon.OrbitPhysicalNormalize

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {ι τ σ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] {k : ℕ}

/-- Independent changes of coordinates on two registers are implemented
by a single unitary on the product register. -/
theorem rankExact_prod_unitary (X : σ → Matrix ι ι ℂ) (D : σ → Matrix τ τ ℂ)
    (U : Matrix ι ι ℂ) (V : Matrix τ τ ℂ) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (h : RankExact k (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i)) :
    RankExact k (fun i => (Uᴴ * X i * U) ⊗ₖ (Vᴴ * D i * V))
      (fun i => (Uᴴ * X i * U) ⊗ₖ (Vᴴ * D i * V)) := by
  have huv : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hu, hv, one_kronecker_one]
  simpa only [conjTranspose_kronecker, ← mul_kronecker_mul] using
    rankExact_unitary _ _ huv h

theorem orbit_aux_diag {A B : Matrix τ τ ℂ} (ha : A.PosDef) (hb : B.PosDef) :
    ∃ (d : τ → ℝ) (V : Matrix τ τ ℂ), Vᴴ * V = 1 ∧
      Vᴴ * A * V = Matrix.diagonal (fun j => (d j : ℂ)) ∧
      (∀ j, 0 < d j) ∧ (Vᴴ * B * V).PosDef := by
  let h := ha.isHermitian
  let V := h.eigenvectorUnitary.val
  have hv : Vᴴ * V = 1 := h.eigenvectorUnitary.property.1
  have hi : Function.Injective V.mulVec := by
    intro x y he
    have hs := congrArg (fun z => Vᴴ *ᵥ z) he
    simpa only [mulVec_mulVec, hv, one_mulVec] using hs
  refine ⟨h.eigenvalues, V, hv, ?_, ha.eigenvalues_pos, hb.conjTranspose_mul_mul_same hi⟩
  have hd : A = V * Matrix.diagonal (fun j => (h.eigenvalues j : ℂ)) * Vᴴ :=
    h.spectral_theorem
  refine (congrArg (fun M => Vᴴ * M * V) hd).trans ?_
  simp only [← Matrix.mul_assoc, hv, Matrix.one_mul]
  rw [Matrix.mul_assoc, hv, Matrix.mul_one]

theorem orbit_aux_injective {A B : Matrix τ τ ℂ} (ha : A.PosDef) (hb : B.PosDef)
    (t : ℕ) : Function.Injective (A^t * (B * A⁻¹) * (A⁻¹)^t).mulVec :=
  Matrix.mulVec_injective_of_isUnit
    (((ha.isUnit.pow t).mul (hb.isUnit.mul ha.inv.isUnit)).mul (ha.inv.isUnit.pow t))

private theorem orbit_kronecker_pow (A : Matrix ι ι ℂ) (B : Matrix τ τ ℂ) (n : ℕ) :
    (A ⊗ₖ B)^n = (A^n) ⊗ₖ (B^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_kronecker_one]
  | succ n ih => rw [pow_succ, ih, ← mul_kronecker_mul, pow_succ, pow_succ]

/-- Splitting the orbit on a product preserves the same time parameter
on both factors and the same branch family for all inputs. -/
theorem rankExact_prod_orbit (X : σ → Matrix ι ι ℂ) (D : σ → Matrix τ τ ℂ)
    (a : σ) (hx : (X a).PosDef) (hd : (D a).PosDef)
    (h : RankExact k (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i)) :
    ∃ r : ℕ, ∃ L : Fin r → Matrix (ι × τ) (ι × τ) ℂ, (∑ j, L j * (L j)ᴴ) = 1 ∧
      (∀ j, (L j).rank ≤ k) ∧ ∀ j i (t : ℕ),
        let M := (X a)^t * (X i * (X a)⁻¹) * ((X a)⁻¹)^t
        let N := (D a)^t * (D i * (D a)⁻¹) * ((D a)⁻¹)^t
        (M ⊗ₖ N) * L j = L j * (M ⊗ₖ N) := by
  have hi : (X a ⊗ₖ D a)⁻¹ = (X a)⁻¹ ⊗ₖ (D a)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← mul_kronecker_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hx.isUnit),
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hd.isUnit),
      one_kronecker_one]
  obtain ⟨r, L, hu, hr, hc⟩ := rankExact_orbit (fun i => X i ⊗ₖ D i) a (hx.kronecker hd) h
  refine ⟨r, L, hu, hr, ?_⟩
  intro j i t
  simpa only [hi, orbit_kronecker_pow, ← mul_kronecker_mul] using hc j i t

end QuantumCommon
