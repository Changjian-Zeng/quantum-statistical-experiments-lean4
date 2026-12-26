import QuantumSpectral.OrbitTrace
import QuantumSpectral.OrbitTest

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality Set MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

private theorem congr_le {A B : Space m} (h : A ≤ B) (Z : Space m) :
    Z * A * Zᴴ ≤ Z * B * Zᴴ := by
  have t := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same Z
  rw [Matrix.mul_sub,Matrix.sub_mul] at t
  exact Matrix.le_iff.mpr t

/-- The factors can be singular and need not be square roots. -/
theorem gram_factor (X P : Space m) :
    X*Xᴴ ≤ P*Pᴴ ↔ ∃ C : Space m, C*Cᴴ ≤ 1 ∧ X = P*C := by
  constructor
  · intro h
    let A := P*Pᴴ
    obtain ⟨B,e,_⟩ := projection_trace A
    let R := 1 - A*B
    have rt : R*A = 0 := by
      unfold R
      rw [Matrix.sub_mul,one_mul,e,sub_self]
    have fix (Y : Space m) (hy : Y*Yᴴ ≤ A) : A*B*Y = Y := by
      have q := congr_le hy R
      rw [rt,zero_mul,← Matrix.mul_assoc, Matrix.mul_assoc (R*Y),← conjTranspose_mul] at q
      have z := self_mul_conjTranspose_eq_zero.mp
        (le_antisymm q (posSemidef_self_mul_conjTranspose (R*Y)).nonneg)
      unfold R at z
      rwa [Matrix.sub_mul,one_mul,sub_eq_zero,eq_comm] at z
    let W := Pᴴ * B
    let Z := W*P
    have ez : Zᴴ * Z = Zᴴ := by
      change (Pᴴ * B * P)ᴴ * (Pᴴ * B * P) = (Pᴴ * B * P)ᴴ
      rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
      calc
        _ = Pᴴ * Bᴴ * (A*B*P) := by simp only [A,Matrix.mul_assoc]
        _ = _ := by rw [fix P le_rfl,Matrix.mul_assoc]
    have hz : Z = Zᴴ := by
      have t := congrArg conjTranspose ez
      rw [conjTranspose_mul,conjTranspose_conjTranspose,ez] at t
      exact t.symm
    have le : Z*Zᴴ ≤ 1 := by
      have id : Z*Zᴴ = Zᴴ := by
        calc Z*Zᴴ = Zᴴ*Z := by rw [← hz]
             _ = Zᴴ := ez
      have t := (posSemidef_self_mul_conjTranspose (1-Z)).nonneg
      rw [conjTranspose_sub,conjTranspose_one,Matrix.mul_sub,Matrix.sub_mul,
        one_mul,mul_one,Matrix.sub_mul,one_mul,id,sub_self,sub_zero] at t
      rw [id,← hz]
      exact sub_nonneg.mp t
    refine ⟨W*X,?_,?_⟩
    · have l := congr_le h W
      simp only [← Matrix.mul_assoc] at l
      rw [conjTranspose_mul,← Matrix.mul_assoc]
      apply l.trans
      unfold Z at le
      rwa [conjTranspose_mul,← Matrix.mul_assoc] at le
    · unfold W
      simpa only [A,Matrix.mul_assoc] using (fix X h).symm
  · rintro ⟨C,h,rfl⟩
    have t := congr_le h P
    rw [Matrix.mul_one] at t
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc P C Cᴴ]
    exact t

end QuantumSpectral
