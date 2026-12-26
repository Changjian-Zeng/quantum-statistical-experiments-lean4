import QuantumSpectral.HeightNet

/-! Removing the scalar direction sharpens the exponent of the order net.
No topology on the label space is needed. -/
noncomputable section
namespace QuantumSpectral
open Matrix Module Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

private def realTrace (m : ℕ) : herm m →ₗ[ℝ] ℝ where
  toFun X := X.val.trace.re
  map_add' X Y := by simp [trace_add]
  map_smul' c X := by simp [trace_smul]

private theorem rank_bound (m : ℕ) : finrank ℝ (realTrace m).ker ≤ m^2 - 1 := by
  have e := (realTrace m).finrank_range_add_finrank_ker
  have d := herm_dim m
  by_cases hm : m = 0
  · subst m
    exact (Submodule.finrank_le (realTrace 0).ker).trans d
  have surj : Function.Surjective (realTrace m) := by
    intro c
    have h : ((c/(m:ℝ)) • (1 : Space m)).IsHermitian := by
      simp [IsHermitian]
    refine ⟨⟨_,h⟩,?_⟩
    change ((c/(m:ℝ)) • (1 : Space m)).trace.re = c
    rw [trace_smul, Complex.smul_re, smul_eq_mul, trace_one, Fintype.card_fin,
      Complex.natCast_re, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm)]
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, finrank_self] at e
  omega

variable {m : ℕ} {K : Type}

private def height (X : Space m) : ℝ := X.trace.re / m

private theorem split_zero {X : Space m} (hx : X.IsHermitian) :
    (X - height X • (1 : Space m)).trace = 0 := by
  by_cases hm : m = 0
  · subst m
    simp [Matrix.trace]
  have h : X.trace.im = 0 := by
    have h' := congrArg Complex.im (trace_conjTranspose X)
    rw [hx.eq, RCLike.star_def, Complex.conj_im] at h'
    linarith only [h']
  rw [trace_sub, sub_eq_zero, trace_smul, trace_one, Fintype.card_fin]
  apply Complex.ext
  · rw [Complex.smul_re, smul_eq_mul, Complex.natCast_re, height,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm)]
  · simp [h]

private def centered (X : Space m) (hx : X.IsHermitian) : (realTrace m).ker :=
  ⟨⟨X - height X • (1 : Space m),hx.sub (by simp [IsHermitian])⟩, by
    rw [LinearMap.mem_ker]
    change (X - height X • (1 : Space m)).trace.re = 0
    rw [split_zero hx, Complex.zero_re]⟩

private theorem centered_le (X : Space m) (hx : X.IsHermitian) : ‖centered X hx‖ ≤ ‖X‖ := by
  let Z := X - height X • (1 : Space m)
  have zero : Z.trace = 0 := split_zero hx
  have pyth : ‖Z + height X • (1 : Space m)‖^2 =
      ‖Z‖^2 + ‖height X • (1 : Space m)‖^2 := by
    rw [← frobenius_square, ← frobenius_square, ← frobenius_square]
    simp [sq, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, trace_add,
      trace_smul, trace_conjTranspose, zero]
  have add : Z + height X • (1 : Space m) = X := sub_add_cancel _ _
  rw [add] at pyth
  change ‖Z‖ ≤ ‖X‖
  exact le_of_sq_le_sq (pyth.symm ▸ le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg X)

private theorem high_bound {R : ℝ} (hR : 0 < R) {X : Space m} (hx : ‖X‖ ≤ R) :
    height X ≤ R := by
  unfold height
  by_cases hm : m = 0
  · simp [hm, hR.le]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))).mpr
  rw [Matrix.trace, Complex.re_sum]
  calc
    _ ≤ ∑ _ : Fin m, R := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Matrix.diag_apply]
      exact (Complex.re_le_norm _).trans ((Matrix.norm_apply_le_frobenius_norm X i i).trans hx)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

theorem additive_net (A : K → Space m) {R ε : ℝ} (hR : 0 < R) (he : 0 < ε)
    (ha : ∀ x, (A x).IsHermitian) (upper : ∀ x, ‖A x‖ ≤ R) :
    ∃ s : Finset K, (s.card : ℝ) ≤ (1+2*R/ε)^(m^2-1) ∧
      ∀ y, ∃ x ∈ s, A y ≤ A x + ε • (1 : Space m) := by
  let F (x : K) := centered (A x) (ha x)
  let g (x : K) := height (A x)
  have hg : BddAbove (range g) := ⟨R, by rintro _ ⟨x,rfl⟩; exact high_bound hR (upper x)⟩
  obtain ⟨s,b,c⟩ := height_net F g hg hR he
    (fun i => (centered_le _ (ha i)).trans (upper i))
  refine ⟨s,b.trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity))
    (rank_bound m)), fun y => ?_⟩
  obtain ⟨x,hx,close⟩ := c y
  refine ⟨x,hx,?_⟩
  have adj (z : K) : (A z - g z • (1 : Space m)).IsHermitian :=
    (ha z).sub (by simp [IsHermitian])
  have bound := upper_order ((adj y).sub (adj x)) (le_sub_iff_add_le.mpr close)
  rw [sub_sub_sub_comm (A y), sub_smul, sub_smul, sub_le_sub_iff_right] at bound
  exact sub_le_iff_le_add'.mp bound

theorem traceless_net (A : K → Space m) {δ R t : ℝ}
    (hd : 0 < δ) (hR : 0 < R) (ht : 0 < t) (lt : t < 1)
    (ha : ∀ x, (A x).PosSemidef) (low : ∀ x, δ • (1 : Space m) ≤ A x)
    (upper : ∀ x, ‖A x‖ ≤ R) :
    ∃ s : Finset K, (s.card : ℝ) ≤ (1+2*R*t/((1-t)*δ))^(m^2-1) ∧
      ∀ y, ∃ x ∈ s, t • A y ≤ A x := by
  let r := (1-t)*δ/t
  have hp := sub_pos.mpr lt
  have hr : 0 < r := div_pos (mul_pos hp hd) ht
  obtain ⟨s,size,cover⟩ := additive_net A hR hr (fun i => (ha i).isHermitian) upper
  have e : 2*R/r = 2*R*t/((1-t)*δ) := by unfold r; field_simp
  rw [e] at size
  refine ⟨s,size,fun y => ?_⟩
  obtain ⟨x,hx,near⟩ := cover y
  refine ⟨x,hx,?_⟩
  have a : t • A y ≤ t • (A x + r • (1 : Space m)) := by
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp near).smul ht.le
  have b : (1-t) • (δ • (1 : Space m)) ≤ (1-t) • A x := by
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp (low x)).smul hp.le
  rw [smul_add, smul_smul, show t*r = (1-t)*δ from mul_div_cancel₀ _ ht.ne',
    mul_smul] at a
  exact a.trans ((add_le_add le_rfl b).trans_eq (by rw [← add_smul, add_sub_cancel, one_smul]))

end QuantumSpectral
