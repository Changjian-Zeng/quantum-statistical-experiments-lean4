import ReturnBalance

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory QuantumCommon
open scoped ComplexOrder MatrixOrder Kronecker

theorem pair_slice_nonzero {b r : ℕ} {A B : Space b} {J : Matrix (Fin b) (Fin r) ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hs : J * Jᴴ * A = A)
    (hne : A * B ≠ 0) : Jᴴ * B * J ≠ 0 := by
  intro hz
  obtain ⟨C,hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  rw [Matrix.star_eq_conjTranspose] at hc
  have hg : (C * J)ᴴ * (C * J) = 0 := by
    rw [hc] at hz
    simpa only [conjTranspose_mul,Matrix.mul_assoc] using hz
  have hj : C * J = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hg,trace_zero])
  have hk : Jᴴ * B = 0 := by
    rw [hc,← Matrix.mul_assoc,← conjTranspose_mul,hj,conjTranspose_zero,Matrix.zero_mul]
  have ht : A * (J * Jᴴ) = A := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,ha.isHermitian.eq] using
      congrArg Matrix.conjTranspose hs
  apply hne
  rw [← ht,Matrix.mul_assoc,Matrix.mul_assoc J Jᴴ B,hk,Matrix.mul_zero,Matrix.mul_zero]

theorem pair_slice_intersection {r : ℕ} {D : Fin 2 → Space r}
    (hd : (D 0).PosDef) (hne : D 1 ≠ 0) :
    ∃ x, x ≠ 0 ∧ ∀ i, x ∈ LinearMap.range (D i).mulVecLin := by
  have hn : ∃ v, D 1 *ᵥ v ≠ 0 := by
    by_contra! h
    apply hne
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [h,Matrix.zero_mulVec]
  obtain ⟨v,hv⟩ := hn
  refine ⟨D 1 *ᵥ v,hv,fun i => ?_⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · refine ⟨(D 0)⁻¹ *ᵥ (D 1 *ᵥ v),?_⟩
    rw [mulVecLin_apply,mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hd.isUnit),one_mulVec]
  exact ⟨v,rfl⟩

theorem pair_slice_tensor {F : Type} [Fintype F] [DecidableEq F] {b r : ℕ}
    (P : Matrix F F ℂ) (A : Space b) (J : Matrix (Fin b) (Fin r) ℂ) :
    ((1 : Matrix F F ℂ) ⊗ₖ J)ᴴ * (P ⊗ₖ A) * ((1 : Matrix F F ℂ) ⊗ₖ J) =
      P ⊗ₖ (Jᴴ * A * J) := by
  rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem pair_comparison {F E : Type} [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]
    {b k : ℕ} {P : Fin 2 → Matrix F F ℂ} {Q : Fin 2 → Matrix E E ℂ}
    {A : Fin 2 → Space b}
    (hp : ∀ i, IsFaithfulState (P i)) (hq : ∀ i, IsFaithfulState (Q i))
    (ha : ∀ i, IsQuantumState (A i)) (hne : A 0 * A 1 ≠ 0)
    (hex : RankExact k (fun i => P i ⊗ₖ A i) (fun i => Q i ⊗ₖ A i)) :
    faithfulComparison k P Q := by
  obtain ⟨Φ,hr,hΦ⟩ := hex
  have out (i) : Φ.apply (P i ⊗ₖ A i) = Q i ⊗ₖ A i := hΦ i
  have fixed : auxMarginal (Φ.apply (P 0 ⊗ₖ A 0)) = A 0 := by
    rw [out]
    ext x y
    simp only [auxMarginal,Matrix.of_apply,kronecker_apply,← Finset.sum_mul]
    change (Q 0).trace * A 0 x y = _
    rw [(hq 0).2,one_mul]
  obtain ⟨r,_,J,hj,hd,hs,stay⟩ := steady_support Φ (hp 0).1 (ha 0) fixed
  let D := fun i => Jᴴ * A i * J
  let U := (1 : Matrix F F ℂ) ⊗ₖ J
  let V := (1 : Matrix E E ℂ) ⊗ₖ J
  have hu : Uᴴ * U = 1 := steady_tensor_iso F hj
  have hv : Vᴴ * V = 1 := steady_tensor_iso E hj
  have he (j) : V * (Vᴴ * Φ.kraus j * U) = Φ.kraus j * U := by
    simpa only [U,V,Matrix.mul_assoc] using stay j
  have ne : D 1 ≠ 0 := pair_slice_nonzero (ha 0).1 (ha 1).1 hs hne
  refine shared_comparison (fun i => (hp i).1) (fun i => (hq i).1)
    ⟨r,D,fun i => (ha i).1.conjTranspose_mul_mul_same J,
      pair_slice_intersection (D := D) hd ne,carry_channel Φ U V hu hv he,
      fun j => (carry_channel_rank Φ U V hu hv he j).trans (hr j),fun i => ?_⟩
  have lo : Uᴴ * (P i ⊗ₖ A i) * U = P i ⊗ₖ D i := pair_slice_tensor _ _ _
  have hi : Vᴴ * Φ.apply (P i ⊗ₖ A i) * V = Q i ⊗ₖ D i := by
    rw [out]
    exact pair_slice_tensor _ _ _
  have ht : (Vᴴ * Φ.apply (P i ⊗ₖ A i) * V).trace = (Uᴴ * (P i ⊗ₖ A i) * U).trace := by
    rw [hi,lo,trace_kronecker,trace_kronecker,(hp i).2,(hq i).2]
  have eq := carry_equal Φ U V hu hv he ((hp i).1.posSemidef.kronecker (ha i).1) ht
  rwa [lo,hi] at eq

end LieMemory