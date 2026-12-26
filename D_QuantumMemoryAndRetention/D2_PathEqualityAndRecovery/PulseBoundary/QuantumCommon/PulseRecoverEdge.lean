import QuantumCommon.PulseRecoverLimit

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (K : CPTPMap ι κ) {R : Matrix ι ι ℂ} {S : Matrix κ κ ℂ}

theorem pulse_recover_edge_sum (L U : Matrix ι ι ℂ) (E : Matrix κ κ ℂ)
    (hu : U * Uᴴ = 1) :
    (∑ j, (E * K.kraus j * L * U) * (E * K.kraus j * L * U)ᴴ) =
      E * K.apply (L * Lᴴ) * Eᴴ := by
  change _ = E * (∑ j, K.kraus j * (L * Lᴴ) * (K.kraus j)ᴴ) * Eᴴ
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hu' (Z : Matrix κ ι ℂ) : Z * U * (Z * U)ᴴ = Z * Zᴴ := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U,hu,Matrix.one_mul]
  rw [hu']
  simp only [conjTranspose_mul,Matrix.mul_assoc]

theorem pulse_recover_edge {L U : Matrix ι ι ℂ} {E M : Matrix κ κ ℂ}
    (hu : U * Uᴴ = 1) (hb : K.apply (L * Lᴴ) ≤ M * Mᴴ)
    (he : (E*M) * (E*M)ᴴ = S) :
    (∑ j, (E * K.kraus j * L * U) * (E * K.kraus j * L * U)ᴴ) ≤ S := by
  rw [pulse_recover_edge_sum K L U E hu]
  have h := ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hb)).mul_mul_conjTranspose_same E).nonneg
  rw [Matrix.mul_sub,Matrix.sub_mul,sub_nonneg] at h
  rw [← he,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc E M Mᴴ]
  exact h

theorem pulse_recover_edge_limit (hr : R.PosSemidef) (ht : trace R = trace S)
    {Ω : Set ℂ} {F : ℂ → Fin K.krausLen → Matrix κ ι ℂ} {b : ℕ → ℂ}
    {L U : Matrix ι ι ℂ} {E M : Matrix κ κ ℂ}
    (h : ∀ z ∈ Ω, F z = fun j => K.kraus j * CFC.sqrt R)
    (hb : ∀ᶠ n in Filter.atTop, b n ∈ Ω)
    (hf : Filter.Tendsto (fun n => F (b n)) Filter.atTop
      (nhds (fun j => E * K.kraus j * L * U)))
    (hu : U * Uᴴ = 1) (hl : K.apply (L * Lᴴ) ≤ M * Mᴴ)
    (he : (E*M) * (E*M)ᴴ = S) : K.apply R = S :=
  pulse_recover_limit K hr ht h hb hf (pulse_recover_edge K hu hl he)

end QuantumCommon
