import QuantumFlags.Source

/-! Each branch from an occupied input label takes values in the span
of the output frames. No rank assumption on the target is needed. -/

namespace QuantumFlags
open Matrix
open scoped ComplexOrder

private theorem row_zero {I H : Type*} [Fintype I] (X : Matrix I I ℂ)
    (hx : X.PosDef) (Y : Matrix H I ℂ) (b : H)
    (hz : ((Y * X * Yᴴ) b b).re = 0) : ∀ i, Y b i = 0 := by
  let v : I → ℂ := fun i => star (Y b i)
  have zero : v = 0 := by
    by_contra hv
    have h := (Complex.pos_iff.mp (hx.dotProduct_mulVec_pos hv)).1
    have eq : (Y * X * Yᴴ) b b = star v ⬝ᵥ X *ᵥ v := by
      rw [Matrix.mul_assoc]
      simp [v, Matrix.mul_apply, dotProduct, Matrix.mulVec]
    rw [eq] at hz
    exact h.ne' hz
  intro i
  simpa [v] using congrFun zero i

/-- A weighted positive sum vanishes after applying a map annihilating the
occupied output frames. Faithfulness of the input forces every occupied branch to vanish
under that map. -/
theorem support_range {J R I O H : Type*} [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] [Fintype H] [DecidableEq H]
    (a : J → ℝ) (X : Matrix I I ℂ) (U : Matrix O O ℂ)
    (B : J → Matrix H O ℂ) (T : J → R → Matrix H I ℂ)
    (ha : ∀ j, 0 ≤ a j) (hx : X.PosDef)
    (orth : ∀ k l, 0 < a l → (B k)ᴴ * B l = if k = l then 1 else 0)
    (out : ∑ j, a j • (∑ r, T j r * X * (T j r)ᴴ) = ∑ k, a k • (B k * U * (B k)ᴴ))
    (j : J) (hj : 0 < a j) (r : R) :
    (∑ k, B k * (B k)ᴴ) * T j r = T j r := by
  let D : Matrix H H ℂ := 1 - ∑ k, B k * (B k)ᴴ
  have kill (l : J) (hl : 0 < a l) : D * B l = 0 := by
    unfold D
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sum_mul]
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _) (by
      intro k _ hk
      rw [Matrix.mul_assoc, orth k l hl, ite_eq_right hk, Matrix.mul_zero])]
    rw [Matrix.mul_assoc, orth l l hl, ite_eq_left rfl, Matrix.mul_one, sub_self]
  have weighted : D * (∑ k, a k • (B k * U * (B k)ᴴ)) = 0 := by
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases (ha l).eq_or_lt with he | he
    · simp [← he]
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, kill l he]
    simp
  let Y := fun l s => D * T l s
  have residual : ∑ l, a l • (∑ s, Y l s * X * (Y l s)ᴴ) = 0 := by
    rw [← out] at weighted
    have h := congrArg (fun A => A * Dᴴ) weighted
    simpa only [Y, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.zero_mul] using h
  have z : D * T j r = 0 := by
    ext b i
    let q := fun l s => ((Y l s * X * (Y l s)ᴴ) b b).re
    have nn (l s) : 0 ≤ q l s :=
      (Complex.nonneg_iff.mp (hx.posSemidef.mul_mul_conjTranspose_same (Y l s)).diag_nonneg).1
    have total : ∑ l, a l * (∑ s, q l s) = 0 := by
      have h := congrArg (fun A : Matrix H H ℂ => (A b b).re) residual
      simpa [q, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Complex.re_sum] using h
    have each := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => mul_nonneg (ha l) (Finset.sum_nonneg fun s _ => nn l s))).mp
      total j (Finset.mem_univ j)
    have single := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => nn j s)).mp
      ((mul_eq_zero.mp each).resolve_left hj.ne') r (Finset.mem_univ r)
    exact row_zero X hx (Y j r) b single i
  unfold D at z
  rw [Matrix.sub_mul, Matrix.one_mul] at z
  exact (sub_eq_zero.mp z).symm

end QuantumFlags
