import FiveStates

namespace FiveLabelGain
open Matrix BlockDiagMemory QuantumCommon
open scoped InnerProductSpace

variable (Φ : CPTPMap Src Tgt)

def V (x : Src) : EuclideanSpace ℂ (Fin Φ.krausLen × Tgt) :=
  WithLp.toLp 2 fun i => Φ.kraus i.1 i.2 x

def testVec : EuclideanSpace ℂ (Fin Φ.krausLen × Tgt) :=
  WithLp.toLp 2 fun i => if i.2 = 1 then Φ.kraus i.1 0 e else 0

theorem V_ortho : Orthonormal ℂ (fun g => V Φ (f g)) := by
  apply orthonormal_iff_ite.mpr
  intro g h
  have tp := congrArg (fun A : Matrix Src Src ℂ => A (f g) (f h)) Φ.trace_preserving
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, f, Sum.inr.injEq] at tp
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  simp only [V, PiLp.toLp_apply, Pi.star_apply, f]
  simpa only [mul_comm] using tp

theorem basis_read (x y : Src) (i j : Tgt) :
    Φ.apply (single x y 1) i j = ∑ r, Φ.kraus r i x * star (Φ.kraus r j y) := by
  simp only [CPTPMap.apply, CPMap.apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · rw [mul_single_apply_same, mul_one, conjTranspose_apply]
  · intro k _ hk
    rw [mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
  · simp

theorem anchor_zero (ha : Φ.apply (X (.inl ())) = Y (.inl ())) (r : Fin Φ.krausLen) :
    Φ.kraus r 1 e = 0 := by
  have hz := congrArg (fun A => A 1 1) ha
  simp [X, Y, basis_read, RCLike.star_def, Complex.mul_conj,
    ← Complex.ofReal_sum] at hz
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hz r
      (Finset.mem_univ _))

theorem test_unit (ha : Φ.apply (X (.inl ())) = Y (.inl ())) : ‖testVec Φ‖ ^ 2 = 1 := by
  have hz := congrArg (fun A => A 0 0) ha
  simp [X, Y, basis_read] at hz
  have hself : ⟪testVec Φ, testVec Φ⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    simpa [testVec, Fin.sum_univ_two] using hz
  rw [inner_self_eq_norm_sq_to_K] at hself
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, Complex.ofReal_one]
  exact hself

theorem X_diff (g : G) :
    X (.inr (g,true)) - X (.inr (g,false)) = single e (f g) 1 + single (f g) e 1 := by
  ext i j
  simp [X, sign, single_apply]
  split_ifs <;> ring

theorem projection (h : ∀ i, Φ.apply (X i) = Y i) (g : G) :
    ⟪V Φ (f g), testVec Φ⟫_ℂ = (w : ℂ) := by
  have hi := congrArg (fun A => A 0 1)
    (congrArg₂ (· - ·) (h (.inr (g,true))) (h (.inr (g,false))))
  rw [← Φ.apply_sub, X_diff, Φ.apply_add] at hi
  simp [basis_read, anchor_zero Φ (h _), Y, sign] at hi
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  simp [V, testVec]
  rw [hi]
  norm_num [w]

theorem no_plain : ¬ Exact X Y := by
  rintro ⟨Ψ,h⟩
  have hb := (V_ortho Ψ).sum_inner_products_le (s := Finset.univ) (testVec Ψ)
  simp_rw [projection Ψ h, test_unit Ψ (h _), Complex.norm_real] at hb
  norm_num [G, w, Real.norm_eq_abs] at hb

end FiveLabelGain
