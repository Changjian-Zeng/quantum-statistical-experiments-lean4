import QuantumCommon.ArcTaylorOrbit

/-! Finite averages of channels, applied to output permutation averaging.
The resulting channel fixes every output already in the invariant algebra. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
set_option maxHeartbeats 800000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype I] [DecidableEq I] in
private theorem arcSlack_uniform_sum {E : Type} [Fintype E] [Nonempty E] (A : Sq I) :
    ((Fintype.card E : ℂ)⁻¹) • (∑ _ : E, A) = A := by
  have hn : (Fintype.card E : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hn]

theorem arcSlack_average_maps {E : Type} [Fintype E] [Nonempty E] (T : E → CPTPMap I J) :
    ∃ U : CPTPMap I J, ∀ X,
      U.apply X = (Fintype.card E : ℂ)⁻¹ • ∑ e, (T e).apply X := by
  let r : ℂ := (Real.sqrt (Fintype.card E : ℝ) : ℂ)⁻¹
  have he : star r * r = (Fintype.card E : ℂ)⁻¹ := by
    simp only [r,star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_inv,
      ← Complex.ofReal_mul,Real.mul_self_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  have he' : r * star r = (Fintype.card E : ℂ)⁻¹ := (mul_comm _ _).trans he
  let K := fun z : Σ e, Fin (T e).krausLen => r • (T z.1).kraus z.2
  let a := Fintype.equivFin (Σ e, Fin (T e).krausLen)
  have hK : ∑ j, (K (a.symm j))ᴴ * K (a.symm j) = 1 := by
    rw [← a.sum_comp]
    simp only [Equiv.symm_apply_apply,Fintype.sum_sigma,K,conjTranspose_smul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,he',← Finset.smul_sum]
    have h (e : E) : ∑ j, ((T e).kraus j)ᴴ * (T e).kraus j = 1 := (T e).trace_preserving
    simp only [h,arcSlack_uniform_sum]
  refine ⟨⟨⟨_,fun j => K (a.symm j)⟩,hK⟩,fun X => ?_⟩
  change ∑ j, K (a.symm j) * X * (K (a.symm j))ᴴ = _
  rw [← a.sum_comp]
  simp only [Equiv.symm_apply_apply,Fintype.sum_sigma,K,conjTranspose_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,he,← Finset.smul_sum,CPTPMap.apply,CPMap.apply]

theorem arcSlack_average {n : ℕ} (T : CPTPMap I (Fin n → J)) :
    ∃ U : CPTPMap I (Fin n → J), (∀ X, U.apply X ∈ arcOrbit J n) ∧
      (∀ X, T.apply X ∈ arcOrbit J n → U.apply X = T.apply X) := by
  let e := fun σ : Equiv.Perm (Fin n) => Equiv.arrowCongr σ.symm (Equiv.refl J)
  let R := fun σ => relabel (Equiv.refl I) (e σ) T
  obtain ⟨U,hu⟩ := arcSlack_average_maps R
  have he (X : Sq I) (σ : Equiv.Perm (Fin n)) :
      (R σ).apply X = (T.apply X).submatrix (e σ) (e σ) := by
    simpa [R] using relabel_apply (Equiv.refl I) (e σ) T X
  refine ⟨U,?_,?_⟩
  · intro X σ x y
    rw [hu]
    simp only [Matrix.smul_apply,Matrix.sum_apply,he,submatrix_apply]
    apply congrArg (fun z : ℂ => (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ • z)
    exact Equiv.sum_comp (Equiv.mulLeft σ)
      (fun τ => T.apply X (x ∘ τ) (y ∘ τ))
  · intro X hx
    have h (σ : Equiv.Perm (Fin n)) : (R σ).apply X = T.apply X := by
      rw [he]
      ext x y : 1
      exact hx σ x y
    rw [hu]
    simp only [h,arcSlack_uniform_sum]

end QuantumCommon
