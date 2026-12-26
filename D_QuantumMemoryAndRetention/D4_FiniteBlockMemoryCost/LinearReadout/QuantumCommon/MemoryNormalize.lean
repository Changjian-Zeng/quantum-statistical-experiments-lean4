import QuantumCommon.MemoryFactor
import QuantumCommon.Policies
import CatalystCenterPetz.FixedPointCommutant

namespace QuantumCommon
open Matrix CatalystCenterPetz
open scoped ComplexOrder MatrixOrder
variable {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}

theorem state_square_inverse (hp : IsPD P) :
    ∃ A B : Matrix (Fin d) (Fin d) ℂ,
      A = CFC.sqrt P ∧ B = A⁻¹ ∧ Aᴴ = A ∧ A * A = P ∧ A * B = 1 ∧ B * A = 1 := by
  have ht : P.PosDef := (zero_pd_iff P).mp hp
  let A := CFC.sqrt P
  have ha : A * A = P := CFC.sqrt_mul_sqrt_self P ht.posSemidef.nonneg
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp ht.isUnit
  rw [← ha,Matrix.det_mul] at hd
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr fun h => hd.ne_zero (by rw [h,zero_mul])
  exact ⟨A,A⁻¹,rfl,rfl,(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq,
    ha,Matrix.mul_nonsing_inv A hu,Matrix.nonsing_inv_mul A hu⟩

/-- Normalization simultaneously transports every fixed input and cannot
increase any branch rank. The statement is independent of a choice of Kraus
representation and only needs one strictly positive fixed matrix. -/
theorem normalize_memory (U : CPTPMap d d) (hp : IsPD P) (hf : U.apply P = P) :
    ∃ V : CPTPMap d d,
      V.apply P = P ∧
      (∀ Q, U.apply Q = Q →
        V.dualApply ((CFC.sqrt P)⁻¹ * Q * ((CFC.sqrt P)⁻¹)ᴴ) =
          (CFC.sqrt P)⁻¹ * Q * ((CFC.sqrt P)⁻¹)ᴴ) ∧
      ∀ t, ∃ s, (V.K t).rank ≤ (U.K s).rank := by
  obtain ⟨A,B,rfl,rfl,hs,ha,hab,hba⟩ := state_square_inverse hp
  let A := CFC.sqrt P
  let B := A⁻¹
  let L := fun t => B * U.K t * A
  have hab' : A * B = 1 := hab
  have hba' : B * A = 1 := hba
  have h1 : A * Aᴴ = P := by change Aᴴ = A at hs; rw [hs]; exact ha
  have h2 : Aᴴ * A = P := by change Aᴴ = A at hs; rw [hs]; exact ha
  have hb1 : B * P * Bᴴ = 1 := by
    rw [← h1,← Matrix.mul_assoc B A Aᴴ,hba',Matrix.one_mul,← Matrix.conjTranspose_mul,
      hba',Matrix.conjTranspose_one]
  have hb2 : Bᴴ * P * B = 1 := by
    rw [← h2,Matrix.mul_assoc,Matrix.mul_assoc,hab',Matrix.mul_one,← Matrix.conjTranspose_mul,
      hab',Matrix.conjTranspose_one]
  have hu : ∑ t, L t * (L t)ᴴ = 1 := by
    calc
      _ = B * U.apply P * Bᴴ := by
        rw [CPTPMap.apply,Matrix.mul_sum,Matrix.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        simp only [L,Matrix.conjTranspose_mul,Matrix.mul_assoc]
        rw [← Matrix.mul_assoc A Aᴴ,h1]
      _ = 1 := by rw [hf,hb1]
  let V : CPTPMap d d := ⟨U.r,fun t => (L t)ᴴ,by simpa only [conjTranspose_conjTranspose] using hu⟩
  refine ⟨V,?_,?_,?_⟩
  · calc
      _ = Aᴴ * (∑ t, (U.K t)ᴴ * U.K t) * A := by
        rw [CPTPMap.apply,Matrix.mul_sum,Matrix.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        simp only [V,L,conjTranspose_conjTranspose,Matrix.conjTranspose_mul,Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P B,← Matrix.mul_assoc Bᴴ (P * B),← Matrix.mul_assoc Bᴴ P,
          hb2,Matrix.one_mul]
      _ = P := by rw [U.trace_preserving,Matrix.mul_one,h2]
  · intro Q hq
    change V.dualApply (B * Q * Bᴴ) = B * Q * Bᴴ
    calc
      _ = B * U.apply Q * Bᴴ := by
        rw [CPTPMap.dualApply,CPTPMap.apply,Matrix.mul_sum,Matrix.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        have hh : Bᴴ * Aᴴ = 1 := by rw [← Matrix.conjTranspose_mul,hab',conjTranspose_one]
        simp only [V,L,conjTranspose_conjTranspose,Matrix.conjTranspose_mul,Matrix.mul_assoc]
        rw [← Matrix.mul_assoc A B,hab',Matrix.one_mul,← Matrix.mul_assoc Bᴴ Aᴴ,hh,Matrix.one_mul]
      _ = _ := by rw [hq]
  · intro t
    exact ⟨t,by simpa only [V,L,Matrix.rank_conjTranspose] using
      memory_factor_rank B (U.K t) A⟩

end QuantumCommon
