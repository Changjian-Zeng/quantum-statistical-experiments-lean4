import NcFloorBase

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable (U Q : Type) [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

theorem floor_choi (γ : ℝ) :
    choiOnPairs (FloorMap U Q γ) =
      (1-γ) • vecProj (FloorVec (1 : Sq (U ⊕ Q))) + (γ / Fintype.card U) • FloorH U Q := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have hs : (single a b (1 : ℂ)).trace = if a = b then 1 else 0 := by
    by_cases h : a = b
    · subst b; simp
    simp [h,trace_single_eq_of_ne _ _ _ h]
  simp only [choiOnPairs,of_apply,floor_map_apply,Matrix.add_apply,Matrix.smul_apply,hs,
    vecProj_apply,Matrix.one_apply,kroneckerMap_apply,Matrix.single_apply]
  congr 1
  · simp [eq_comm,ite_and]
    split_ifs <;> rfl
  by_cases h : a = b <;> simp [h,div_eq_mul_inv,mul_assoc]

theorem floor_h_mulvec (M : Sq (U ⊕ Q)) :
    FloorH U Q *ᵥ FloorVec M = FloorVec (FloorP U Q * M) := by
  ext ⟨a,i⟩
  simp [mulVec,dotProduct,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,
    Matrix.one_apply,ite_mul]

omit [Fintype U] [Fintype Q] in
theorem floor_h_adj : (FloorH U Q)ᴴ = FloorH U Q := by
  rw [conjTranspose_kronecker,conjTranspose_one,floor_p_adj]

theorem floor_h_idem : FloorH U Q * FloorH U Q = FloorH U Q := by
  rw [← mul_kronecker_mul,Matrix.mul_one,floor_p_idem]

theorem floor_h_psd : (FloorH U Q).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (FloorH U Q)
  rwa [floor_h_adj,floor_h_idem] at h

theorem floor_choi_psd {γ : ℝ} (hg : 0 ≤ γ) (hu : γ ≤ 1) :
    (choiOnPairs (FloorMap U Q γ)).PosSemidef := by
  rw [floor_choi]
  exact ((vecProj_posSemidef _).smul (sub_nonneg.mpr hu)).add
    ((floor_h_psd U Q).smul (div_nonneg hg (Nat.cast_nonneg _)))

theorem floor_channel [Nonempty U] {γ : ℝ} (hg : 0 ≤ γ) (hu : γ ≤ 1) :
    QCert.channel (FloorMap U Q γ) :=
  (channel_iff_choi _).mpr ⟨floor_map_trace U Q γ,floor_choi_psd U Q hg hu⟩

end NoncommutingTargetRates
