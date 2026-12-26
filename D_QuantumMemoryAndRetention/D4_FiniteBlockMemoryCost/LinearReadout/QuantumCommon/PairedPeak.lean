import QuantumCommon.PairedAssembly

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open QuantumCat
variable {d : ℕ} {A P : Matrix (Fin d) (Fin d) ℂ}

theorem peak_diagonal {p : Fin d → ℝ} (hp : ∀ i, 0 ≤ p i) (hm : ∀ i, p i ≤ 1) :
    capturesTop (diagonal fun i => (p i : ℂ)) (coordProj (Finset.univ.filter fun i => p i = 1)) := by
  refine ⟨PosSemidef.diagonal (fun i => ?_),?_,?_⟩
  · exact Complex.nonneg_iff.mpr ⟨hp i,rfl⟩
  · rw [← diagonal_one, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    exact Complex.nonneg_iff.mpr ⟨by simp [sub_nonneg,hm i],by simp⟩
  · intro x hx
    funext i
    have he := congrFun hx i
    rw [mulVec_diagonal] at he
    rw [coordProj,mulVec_diagonal]
    by_cases hz : x i = 0
    · simp [hz]
    have hu : (p i : ℂ) = 1 := mul_right_cancel₀ hz (he.trans (one_mul _).symm)
    simp [Complex.ofReal_eq_one.mp hu]

theorem peak_rotate {V : Matrix (Fin d) (Fin d) ℂ} (hv : Vᴴ * V = 1)
    (h : capturesTop A P) :
    capturesTop (V * A * Vᴴ) (V * P * Vᴴ) := by
  have hw : V * Vᴴ = 1 := mul_eq_one_comm.mp hv
  refine ⟨h.1.mul_mul_conjTranspose_same V,?_,?_⟩
  · have hs := h.2.1.mul_mul_conjTranspose_same V
    rwa [mul_sub,mul_one,sub_mul,hw] at hs
  · intro x hx
    have hh := congrArg (fun v => Vᴴ *ᵥ v) hx
    simp only [mulVec_mulVec, ← Matrix.mul_assoc,hv,one_mul] at hh
    have he := h.2.2 (Vᴴ *ᵥ x) (by rw [mulVec_mulVec];exact hh)
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, he, mulVec_mulVec, hw,one_mulVec]

theorem positive_peak [NeZero d] (ha : A.PosSemidef) (hne : A ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ U : Matrix (Fin d) (Fin m) ℂ, ∃ c : ℂ, ∃ B : Matrix (Fin d) (Fin d) ℂ,
      Uᴴ * U = 1 ∧ c ≠ 0 ∧ A = c • B ∧ capturesTop B (U * Uᴴ) ∧ B * U = U := by
  classical
  let V := ha.isHermitian.eigenvectorUnitary.val
  let p := ha.isHermitian.eigenvalues
  have hv : Vᴴ * V = 1 := ha.isHermitian.eigenvectorUnitary.property.1
  have hs : A = V * (diagonal fun i => (p i : ℂ)) * Vᴴ := ha.isHermitian.spectral_theorem
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  have ht : 0 < p i := by
    by_contra! hn
    have hz (j) : p j = 0 := le_antisymm ((hi j (Finset.mem_univ _)).trans hn)
      (ha.eigenvalues_nonneg j)
    apply hne
    rw [hs]
    simp [hz]
  let r := fun j => p j / p i
  have hh := peak_diagonal (p := r) (fun j => div_nonneg (ha.eigenvalues_nonneg j) ht.le)
    (fun j => (div_le_one ht).mpr (hi j (Finset.mem_univ _)))
  let S := Finset.univ.filter fun j => r j = 1
  let U := V * coordEmbed S
  let B := V * (diagonal fun j => (r j : ℂ)) * Vᴴ
  have hu : Uᴴ * U = 1 := by
    unfold U
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,hv,Matrix.one_mul,
      coordEmbed_conjTranspose_mul]
  have hp : U * Uᴴ = V * coordProj S * Vᴴ := by
    unfold U
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc V,coordEmbed_mul_conjTranspose]
  have hB : B * (U * Uᴴ) = U * Uᴴ := by
    rw [hp]
    have hD : (diagonal fun j => (r j : ℂ)) * coordProj S = coordProj S := by
      ext a b
      rw [diagonal_mul]
      by_cases h : r a = 1
      · simp [h]
      · simp [coordProj,diagonal_apply,S,h]
    unfold B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V,hv,Matrix.one_mul,← Matrix.mul_assoc _ (coordProj S),hD]
  refine ⟨S.card,Finset.card_pos.mpr ⟨i,by simp [S,r,ht.ne']⟩,U,(p i : ℂ),B,hu,
    Complex.ofReal_ne_zero.mpr ht.ne',?_,by rw [hp];exact peak_rotate hv hh,?_⟩
  · unfold B
    rw [hs,← Matrix.smul_mul,← Matrix.mul_smul]
    congr 2
    ext j l
    simp only [diagonal_apply, Matrix.smul_apply, smul_eq_mul, r, Complex.ofReal_div]
    split
    · exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')).symm
    · exact (mul_zero _).symm
  · have hh' := congrArg (fun M => M * U) hB
    simpa only [Matrix.mul_assoc,hu,Matrix.mul_one] using hh'

end QuantumCommon
