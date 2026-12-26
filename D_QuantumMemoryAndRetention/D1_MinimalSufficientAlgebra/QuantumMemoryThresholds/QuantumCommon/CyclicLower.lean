import QuantumCommon.OrbitPhysical
import QuantumCommon.MemoryFactor

/-! The image of one adjoint Kraus branch contains a full cyclic subspace. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {P : Matrix ι ι ℂ} {u : ι → ℂ}

private theorem cyclic_pos_power (hp : P.PosDef) (n : ℕ) : (P ^ n).PosDef := by
  induction n using Nat.twoStepInduction with
  | zero => rw [pow_zero]; exact Matrix.PosDef.one
  | one => rw [pow_one]; exact hp
  | more n ih _ =>
    have h := ih.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hp.isUnit)
    rw [hp.isHermitian.eq, ← pow_succ' P n, ← pow_succ] at h
    exact h

private theorem cyclic_translate_apply (P : Matrix ι ι ℂ) (u x : ι → ℂ) (t : ℕ) :
    (P^t * (vecProj u * P⁻¹) * (P⁻¹)^t) *ᵥ x =
      (star u ⬝ᵥ ((P⁻¹)^(t+1) *ᵥ x)) • (P^t *ᵥ u) := by
  have he (y : ι → ℂ) : vecProj u *ᵥ y = (star u ⬝ᵥ y) • u := by
    funext i
    simp only [vecProj,mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
    rw [mul_comm _ (u i), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _)
  rw [Matrix.mul_assoc (P^t), Matrix.mul_assoc (vecProj u), ← pow_succ',
    ← mulVec_mulVec, ← mulVec_mulVec, he, mulVec_smul]

/-- A single adjoint branch contains every forward power of the pure vector. -/
theorem cyclic_rank_lower (hp : P.PosDef) (hu : u ≠ 0)
    (h : RankExact k ![P,vecProj u] ![P,vecProj u]) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (fun t : ℕ => (P ^ t) *ᵥ u))) ≤ k := by
  obtain ⟨_,L,hL,hr,hc⟩ := rankExact_orbit ![P,vecProj u] 0 hp h
  let M := fun t : ℕ => P^t * (vecProj u * P⁻¹) * (P⁻¹)^t
  have comm (j) (t : ℕ) : M t * L j = L j * M t := hc j 1 t
  have hn (t : ℕ) : star u ⬝ᵥ ((P⁻¹)^(t+1) *ᵥ u) ≠ 0 :=
    ((cyclic_pos_power hp.inv _).dotProduct_mulVec_pos hu).ne'
  have hM : (M 0) ^ 1 ≠ 0 := by
    rw [pow_one]
    intro hz
    have he := congrArg (fun A => A *ᵥ u) hz
    unfold M at he
    rw [cyclic_translate_apply, pow_zero, one_mulVec, zero_mulVec] at he
    exact smul_ne_zero (hn 0) hu he
  obtain ⟨j,hj⟩ := unital_hit L hL hM
  rw [pow_one] at hj
  obtain ⟨x,hx⟩ : ∃ x, (M 0 * L j) *ᵥ x ≠ 0 := by
    by_contra! hz
    apply hj
    exact Matrix.ext_of_mulVec_single fun i => by rw [hz,zero_mulVec]
  have hmem : u ∈ LinearMap.range (L j).mulVecLin := by
    have hv : (M 0 * L j) *ᵥ x ∈ LinearMap.range (L j).mulVecLin := by
      rw [comm]
      exact ⟨M 0 *ᵥ x, mulVec_mulVec _ _ _⟩
    unfold M at hv hx
    rw [← mulVec_mulVec, cyclic_translate_apply, pow_zero, one_mulVec] at hv hx
    exact ((LinearMap.range (L j).mulVecLin).smul_mem_iff
      (show star u ⬝ᵥ ((P⁻¹)^(0+1) *ᵥ (L j *ᵥ x)) ≠ 0 from
        fun h0 => hx (by rw [h0,zero_smul]))).mp hv
  apply le_trans _ (hr j)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  have hv : M t *ᵥ u ∈ LinearMap.range (L j).mulVecLin := by
    obtain ⟨y,hy⟩ := hmem
    rw [← hy, mulVecLin_apply, mulVec_mulVec, comm]
    exact ⟨M t *ᵥ y, mulVec_mulVec _ _ _⟩
  unfold M at hv
  rw [cyclic_translate_apply] at hv
  exact ((LinearMap.range (L j).mulVecLin).smul_mem_iff (hn t)).mp hv

end QuantumCommon
