import QuantumCommon.Core

/-! Equality in a projection overlap bound for two inputs to a common channel. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {ι ο τ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
  [DecidableEq τ]

omit [DecidableEq τ] in
private theorem overlap_gram (Φ : CPTPMap ι ο) (U V : Matrix ι τ ℂ) :
    ∑ j, (Φ.kraus j * U)ᴴ * (Φ.kraus j * V) = Uᴴ * V := by
  calc
    _ = Uᴴ * (∑ j, (Φ.kraus j)ᴴ * Φ.kraus j) * V := by
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [Φ.trace_preserving, Matrix.mul_one]

omit [DecidableEq τ] in
private theorem overlap_identity (X Y : Matrix ο τ ℂ) (S T : Matrix ο ο ℂ) (c : ℂ)
    (hs : S.IsHermitian) (ht : T.IsHermitian) (hp : T * T = T)
    (hx : S * X = X) (hy : T * Y = Y) :
    (Y - T * X)ᴴ * (Y - T * X) + Xᴴ * (c • (1 : Matrix ο ο ℂ) - S * T * S) * X =
      (Yᴴ * Y - Yᴴ * X) + (c • (Xᴴ * X) - Xᴴ * Y) := by
  have hx' : Xᴴ * S = Xᴴ := by
    simpa only [conjTranspose_mul, hs.eq] using congrArg Matrix.conjTranspose hx
  have hy' : Yᴴ * T = Yᴴ := by
    simpa only [conjTranspose_mul, ht.eq] using congrArg Matrix.conjTranspose hy
  have hxx : Xᴴ * (S * T * S) * X = Xᴴ * (T * X) := by
    rw [Matrix.mul_assoc Xᴴ, Matrix.mul_assoc (S * T), hx, Matrix.mul_assoc S,
      ← Matrix.mul_assoc Xᴴ, hx']
  have htt : T * (T * X) = T * X := by rw [← Matrix.mul_assoc, hp]
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    conjTranspose_mul, ht.eq, ← Matrix.mul_assoc Yᴴ, hy',
    Matrix.mul_assoc Xᴴ T Y, hy, Matrix.mul_assoc Xᴴ T, htt,
    Matrix.mul_sub Xᴴ, Matrix.sub_mul, hxx, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul]
  abel

omit [DecidableEq τ] in
private theorem overlap_annihilate {D : Matrix ο ο ℂ} (hd : D.PosSemidef)
    (X : Matrix ο τ ℂ) (hz : Xᴴ * D * X = 0) : D * X = 0 := by
  obtain ⟨A, ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hd.nonneg
  rw [Matrix.star_eq_conjTranspose] at ha
  have hax : A * X = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Xᴴ, ← Matrix.mul_assoc Aᴴ, ← ha,
      ← Matrix.mul_assoc, hz]
  rw [ha, Matrix.mul_assoc, hax, Matrix.mul_zero]

/-- With the second input scaled by the maximal overlap, each Kraus operator
intertwines the paired inputs and lands in the full extremal eigenspace. -/
theorem kraus_overlap_eq (Φ : CPTPMap ι ο) (U0 U1 : Matrix ι τ ℂ)
    (S0 S1 : Matrix ο ο ℂ) (c : ℂ) (_hc : 0 < c) (h00 : U0ᴴ * U0 = 1)
    (h01 : U0ᴴ * U1 = c • (1 : Matrix τ τ ℂ)) (h11 : U1ᴴ * U1 = c • (1 : Matrix τ τ ℂ))
    (hs0 : S0.IsHermitian) (hs1 : S1.IsHermitian) (hp1 : S1 * S1 = S1)
    (hle : S0 * S1 * S0 ≤ c • (1 : Matrix ο ο ℂ))
    (hx : ∀ j, S0 * (Φ.kraus j * U0) = Φ.kraus j * U0)
    (hy : ∀ j, S1 * (Φ.kraus j * U1) = Φ.kraus j * U1) (j : Fin Φ.krausLen) :
    Φ.kraus j * U1 = S1 * (Φ.kraus j * U0) ∧
      (S0 * S1 * S0) * (Φ.kraus j * U0) = c • (Φ.kraus j * U0) := by
  let X := fun i => Φ.kraus i * U0
  let Y := fun i => Φ.kraus i * U1
  let R := fun i => Y i - S1 * X i
  let D := c • (1 : Matrix ο ο ℂ) - S0 * S1 * S0
  have hd : D.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)
  have h10 : U1ᴴ * U0 = U1ᴴ * U1 := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose (h01.trans h11.symm)
  have hsum : ∑ i, ((R i)ᴴ * R i + (X i)ᴴ * D * X i) = 0 := by
    calc
      _ = ∑ i, (((Y i)ᴴ * Y i - (Y i)ᴴ * X i) + (c • ((X i)ᴴ * X i) - (X i)ᴴ * Y i)) :=
        Finset.sum_congr rfl fun i _ => overlap_identity _ _ _ _ _ hs0 hs1 hp1 (hx i) (hy i)
      _ = 0 := by
        dsimp only [X, Y]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.smul_sum, overlap_gram, overlap_gram, overlap_gram, overlap_gram,
          h10, h00, h01, sub_self, sub_self, zero_add]
  have hr (i) := (Matrix.posSemidef_conjTranspose_mul_self (R i)).nonneg
  have hd' (i) := (hd.conjTranspose_mul_mul_same (X i)).nonneg
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => add_nonneg (hr i) (hd' i))).mp hsum j (Finset.mem_univ _)
  constructor
  · exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp
      (le_antisymm ((le_add_of_nonneg_right (hd' j)).trans hz.le) (hr j)))
  · have h := overlap_annihilate hd (X j)
      (le_antisymm ((le_add_of_nonneg_left (hr j)).trans hz.le) (hd' j))
    dsimp only [D] at h
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at h
    exact (sub_eq_zero.mp h).symm

end QuantumCommon
