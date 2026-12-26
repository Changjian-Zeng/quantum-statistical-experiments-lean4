import QuantumCommon.Policies
import QuantumCat.IntertwiningChoi

/-! Restriction to the support of a finite sum preserves all its positive summands. -/
namespace QuantumCommon
open Matrix QuantumCat
open scoped ComplexOrder MatrixOrder

/-- A single isometry realizes every original row from compressed rows
whose sum is faithful. Neither the individual rows nor their sum need
to be faithful on the original space. -/
theorem corner_common_support {N : ℕ} {σ : Type} [Fintype σ]
    (X : σ → Matrix (Fin N) (Fin N) ℂ) (hx : ∀ i, (X i).PosSemidef)
    (hn : (∑ i, X i) ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ N ∧ ∃ V : Matrix (Fin N) (Fin m) ℂ,
      Vᴴ * V = 1 ∧ (∀ i, X i = V * (Vᴴ * X i * V) * Vᴴ) ∧
      (∑ i, Vᴴ * X i * V).PosDef := by
  classical
  let A := ∑ i, X i
  have hA : IsPSD A :=
    (zero_psd_iff A).mpr (Matrix.posSemidef_sum _ fun i _ => hx i)
  let U := hA.1.eigenvectorUnitary.val
  let μ := hA.1.eigenvalues
  let D := diagonal fun j => (μ j : ℂ)
  have hu : Uᴴ * U = 1 := hA.1.eigenvectorUnitary.property.1
  have hu' : U * Uᴴ = 1 := hA.1.eigenvectorUnitary.property.2
  have hspec : A = U * D * Uᴴ := hA.1.spectral_theorem
  let Y := fun i => Uᴴ * X i * U
  have hy (i : σ) : IsPSD (Y i) :=
    (zero_psd_iff _).mpr ((hx i).conjTranspose_mul_mul_same U)
  have hs : (∑ i, Y i) = D := by
    unfold Y
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    change Uᴴ * A * U = D
    rw [hspec]
    simp only [← Matrix.mul_assoc, hu, Matrix.one_mul]
    rw [Matrix.mul_assoc, hu, Matrix.mul_one]
  let S := Finset.univ.filter (fun j : Fin N => 0 < μ j)
  have hzero (j : Fin N) (hj : j ∉ S) : μ j = 0 :=
    le_antisymm (not_lt.mp (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
      (eigenvalues_nonneg_of_isPSD hA j)
  have hpos : 0 < S.card := by
    by_contra! h
    have hS := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    have hz : D = 0 := by
      have he (j : Fin N) := hzero j (by simp [hS])
      simp [D,he]
    apply hn
    change A = 0
    rw [hspec,hz,Matrix.mul_zero,Matrix.zero_mul]
  have hdiag (i : σ) (j : Fin N) (hj : j ∉ S) : (Y i j j).re = 0 := by
    have hsum : (∑ t, (Y t j j).re) = 0 := by
      have h := congrArg (fun Z : Matrix (Fin N) (Fin N) ℂ => (Z j j).re) hs
      simpa only [Matrix.sum_apply,Complex.re_sum,D,diagonal_apply_eq,
        Complex.ofReal_re,hzero j hj] using h
    exact le_antisymm ((Finset.single_le_sum
      (f := fun t => (Y t j j).re) (fun t _ => (hy t).diag_re_nonneg j)
      (Finset.mem_univ i)).trans_eq hsum) ((hy i).diag_re_nonneg j)
  let W := coordEmbed S
  have hw : Wᴴ * W = 1 := coordEmbed_conjTranspose_mul S
  have hfix (i : σ) : W * (Wᴴ * Y i * W) * Wᴴ = Y i :=
    (psd_supported_on_coordProj S (hy i) (hdiag i)).2.2
  let V := U * W
  have hv (i : σ) : Vᴴ * X i * V = Wᴴ * Y i * W := by
    simp only [V,Y,conjTranspose_mul,Matrix.mul_assoc]
  refine ⟨S.card, hpos, by simpa using Finset.card_le_univ S, V, ?_, ?_, ?_⟩
  · rw [show V = U * W from rfl,conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,hw]
  · intro i
    rw [hv]
    change X i = U * W * (Wᴴ * Y i * W) * (U * W)ᴴ
    rw [conjTranspose_mul, Matrix.mul_assoc U W, Matrix.mul_assoc U,
      ← Matrix.mul_assoc _ Wᴴ, hfix]
    simp only [Y,← Matrix.mul_assoc,hu',Matrix.one_mul]
    rw [Matrix.mul_assoc,hu',Matrix.mul_one]
  · simp only [hv]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum,hs]
    exact (zero_pd_iff _).mp
      (isPD_coordEmbed_compress_pos_diag (μ := μ) S (fun j hj => (Finset.mem_filter.mp hj).2))

end QuantumCommon
