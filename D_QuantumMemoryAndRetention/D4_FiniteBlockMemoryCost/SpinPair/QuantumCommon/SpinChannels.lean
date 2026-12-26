import QuantumCommon.SpinKraus

/-! A single pair of channels for every pair of compatible block operators. -/
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {G Y I : Type} [Fintype G] [Fintype Y] [Fintype I]
    [DecidableEq G] [DecidableEq Y]

private theorem spin_from_family (K : I → Matrix Y G ℂ) (hk : ∑ i, (K i)ᴴ * K i = 1) :
    ∃ Φ : CPTPMap G Y, ∀ X, Φ.apply X = ∑ i, K i * X * (K i)ᴴ := by
  let e := Fintype.equivFin I
  have he : ∑ r, (K (e.symm r))ᴴ * K (e.symm r) = 1 := by
    rw [← e.sum_comp]
    simpa using hk
  refine ⟨{krausLen := Fintype.card I, kraus := fun r => K (e.symm r),
           trace_preserving := he}, fun X => ?_⟩
  change ∑ r, K (e.symm r) * X * (K (e.symm r))ᴴ = _
  rw [← e.sum_comp]
  simp

theorem spin_channels
    (d : I → ℕ) (U : ∀ i, Matrix G (Fin (d i + 1)) ℂ)
    (C : ∀ i, Matrix Y (Fin (d i + 1)) ℂ) (m : I → ℝ)
    (hu : ∀ i, (U i)ᴴ * U i = 1) (hc : ∀ i, (C i)ᴴ * C i = 1)
    (hf : ∑ i, U i * (U i)ᴴ = 1) (hm : ∀ i, 0 < m i)
    (hw : ∑ i, (m i : ℂ)⁻¹ • (C i * (C i)ᴴ) = 1) :
    ∃ Φ : CPTPMap G Y, ∃ Ψ : CPTPMap Y G, ∀ (X : Matrix G G ℂ) (Z : Matrix Y Y ℂ)
      (D : ∀ i, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ),
      (∀ i, X * U i = U i * D i) →
      (∀ i, Z * C i = C i * ((m i : ℂ) • D i)) →
      Φ.apply X = Z ∧ Ψ.apply Z = X := by
  obtain ⟨Φ,hΦ⟩ := spin_from_family _ (spin_forward_complete d U C hc hf)
  obtain ⟨Ψ,hΨ⟩ := spin_from_family _ (spin_reverse_complete d U C m hu hm hw)
  refine ⟨Φ, Ψ, fun X Z D hx hz => ?_⟩
  have hn (i : I) : (m i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hm i).ne'
  constructor
  · rw [hΦ]
    calc
      _ = Z * (∑ i, (m i : ℂ)⁻¹ • (C i * (C i)ᴴ)) := by
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [spinForward, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc X, hx, ← Matrix.mul_assoc, Matrix.mul_assoc (C i) (U i)ᴴ,
          ← Matrix.mul_assoc (U i)ᴴ, hu, Matrix.one_mul, Matrix.mul_smul, ← Matrix.mul_assoc Z, hz,
          Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ (hn i)]
      _ = _ := by rw [hw, Matrix.mul_one]
  · rw [hΨ]
    calc
      _ = X * (∑ i, U i * (U i)ᴴ) := by
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [spinReverse, conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
          conjTranspose_mul, conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, spin_inverse_square (hm i), Matrix.mul_assoc,
          ← Matrix.mul_assoc Z, hz, ← Matrix.mul_assoc, Matrix.mul_assoc (U i) (C i)ᴴ,
          ← Matrix.mul_assoc (C i)ᴴ, hc, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ (hn i),
          ← Matrix.mul_assoc X, hx]
      _ = _ := by rw [hf, Matrix.mul_one]

end QuantumCommon

