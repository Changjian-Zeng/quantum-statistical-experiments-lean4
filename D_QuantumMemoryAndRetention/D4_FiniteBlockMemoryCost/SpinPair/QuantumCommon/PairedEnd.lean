import QuantumCommon.PairedShort

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open QuantumCat
open scoped Kronecker
variable {d : ℕ} {A P : Matrix (Fin d) (Fin d) ℂ}

theorem short_inverse_commute {B : Matrix (Fin d) (Fin d) ℂ} (ha : A.PosDef)
    (hb : B.PosDef) (he : A * B = B * A) : A⁻¹ * B⁻¹ = B⁻¹ * A⁻¹ := by
  have h1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit)
  have h2 := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp hb.isUnit)
  have aux (X Y : Matrix (Fin d) (Fin d) ℂ) (hx : X * X⁻¹ = 1) (hy : Y * Y⁻¹ = 1) :
      (X * Y)⁻¹ = Y⁻¹ * X⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← mul_assoc,mul_assoc X Y,hy,mul_one,hx]
  rw [← aux B A h2 h1,← aux A B h1 h2,he]

/-- The shorted operators themselves are the hypothesis. The intersection
is given in any orthonormal coordinates. No auxiliary support data or
length-dependent certificate is required. -/
theorem shorted_memory_lower [NeZero d] {r n k a : ℕ}
    (Y T : Fin 2 → Matrix (Fin d) (Fin d) ℂ) (hy : ∀ i, (Y i).PosSemidef)
    (V : Matrix (Fin d) (Fin r) ℂ) (hv : Vᴴ * V = 1)
    (hw : ∀ x, (∃ w, V *ᵥ w = x) ↔ (∀ i, ∃ z, Y i *ᵥ z = x))
    (ht : ∀ i, isLayerShort (Y i) V (T i)) (hne : T 0 * T 1 ≠ T 1 * T 0)
    (D : Experiment 2 a) (hd : IsPairwiseNonOrthogonal D)
    (h : ViaMemory k (fun i => tensorPowerMat (Y i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (Y i) n ⊗ₖ D i)) : n+1 ≤ k := by
  have hF (i : Fin 2) : ∃ F : Matrix (Fin d) (Fin r) ℂ, Y i * F = V := by
    have hh (j : Fin r) : ∃ z, Y i *ᵥ z = fun x => V x j := by
      apply (hw _).mp _ i
      exact ⟨Pi.single j 1, by rw [Matrix.mulVec_single_one];rfl⟩
    choose u hu using hh
    exact ⟨Matrix.of fun x j => u j x, Matrix.ext fun x j => congrFun (hu j) x⟩
  choose F hf using hF
  apply intersection_memory_lower Y hy V F hv hf _ _ D hd h
  · intro x hx
    obtain ⟨w,rfl⟩ := (hw x).mpr hx
    rw [mulVec_mulVec w Vᴴ,hv,one_mulVec]
  · intro he
    have hc := short_inverse_commute (short_gram_pd (hy 0) hv (hf 0))
      (short_gram_pd (hy 1) hv (hf 1)) he
    have heq (i) := short_identify (hy i) hv (hf i) (ht i)
    apply hne
    have aux (M N : Matrix (Fin r) (Fin r) ℂ) :
        (V * M * Vᴴ) * (V * N * Vᴴ) = V * (M * N) * Vᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᴴ V,hv,Matrix.one_mul]
    rw [heq 0,heq 1,aux,aux,hc]

end QuantumCommon
