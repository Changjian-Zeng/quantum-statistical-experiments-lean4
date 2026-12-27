import Mathlib
namespace CatSepAnchor
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

open scoped Matrix.Norms.L2Operator in
lemma closedCone (G : Type) [Fintype G] [DecidableEq G] :
    IsClosed {A : Matrix G G ℂ | 0 ≤ A} := isClosed_Ici

open scoped Matrix.Norms.Frobenius
abbrev Sq (G : Type) := Matrix G G ℂ

variable {G : Type} [Fintype G] [DecidableEq G]

lemma gramNorm (A : Sq G) : (Aᴴ * A).trace.re = ‖A‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  have nr (z : ℂ) : ‖z‖ ^ 2 = z.re*z.re + z.im*z.im :=
    (Complex.normSq_eq_norm_sq z).symm.trans (Complex.normSq_apply z)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ((Real.rpow_two _).trans (nr (A i j))).symm

lemma psdBound {A : Sq G} (ha : A.PosSemidef) : ‖A‖ ≤ A.trace.re := by
  let B := CFC.sqrt A
  have hb : Bᴴ = B := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have eq : Bᴴ * B = A := by rw [hb]; exact CFC.sqrt_mul_sqrt_self A ha.nonneg
  rw [← eq, gramNorm, sq]
  simpa only [hb] using frobenius_norm_mul Bᴴ B

scoped notation "halfTrace" => (fun M => Complex.re (Matrix.trace (CFC.abs M)) / 2)

lemma entryBound (A : Sq G) (i j : G) : ‖A i j‖ ≤ 2 * halfTrace A := by
  have eq : ‖CFC.abs A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [← gramNorm, ← gramNorm, (CFC.abs_nonneg A).posSemidef.isHermitian.eq,
      CFC.abs_mul_abs]
    rfl
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (norm_apply_le_frobenius_norm A i j).trans
    ((le_of_sq_le_sq (by rw [eq]) (norm_nonneg _)).trans (psdBound (CFC.abs_nonneg A).posSemidef))

theorem stationary [Nonempty G] (T : Sq G →ₗ[ℝ] Sq G)
    (pos : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (tp : ∀ A, (T A).trace = A.trace) :
    ∃ ρ, ρ.PosSemidef ∧ ρ ≠ 0 ∧ T ρ = ρ := by
  let c := (1 : Sq G).trace
  have hc : c ≠ 0 := by simp [c, trace_one, Fintype.card_ne_zero]
  let S := {A : Sq G | A.PosSemidef ∧ A.trace = c}
  have compactS : IsCompact S := by
    apply (isCompact_closedBall (0 : Sq G) c.re).of_isClosed_subset
    · simp only [S, Set.ofPred_and, ← Matrix.nonneg_iff_posSemidef]
      exact (closedCone G).inter (isClosed_eq (by fun_prop) continuous_const)
    · rintro A ⟨ha, ht⟩
      rw [Metric.mem_closedBall, dist_zero_right, ← ht]
      exact psdBound ha
  have oneS : (1 : Sq G) ∈ S := ⟨PosSemidef.one, rfl⟩
  obtain ⟨ρ,hρ,hmin⟩ := compactS.exists_isMinOn ⟨1,oneS⟩
    (f := fun A => ‖T A - A‖) ((T.continuous_of_finiteDimensional.sub continuous_id).norm.continuousOn)
  refine ⟨ρ,hρ.1,fun e => hc (by rw [← hρ.2,e,trace_zero]),?_⟩
  by_contra bad
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr bad)
  obtain ⟨n,hn⟩ := exists_nat_gt (2*c.re / ‖T ρ - ρ‖)
  have hcn := (norm_nonneg ρ).trans ((psdBound hρ.1).trans_eq (congrArg Complex.re hρ.2))
  have pn : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  let f (i : ℕ) := T^[i] ρ
  have step (i : ℕ) : T (f i) = f (i+1) := (Function.iterate_succ_apply' T i ρ).symm
  have mem (i : ℕ) : f i ∈ S := by
    induction i with
    | zero => exact hρ
    | succ i ih =>
      rw [← step]
      exact ⟨pos _ ih.1,(tp _).trans ih.2⟩
  let D := ∑ i ∈ Finset.range n, f i
  have hd : D.PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    (Finset.sum_nonneg fun i _ => (mem i).1.nonneg)
  have hav : (n:ℝ)⁻¹ • D ∈ S := by
    refine ⟨hd.smul (by positivity : 0 ≤ (n:ℝ)⁻¹),?_⟩
    have a (i : ℕ) : (f i).trace = c := (mem i).2
    unfold D
    rw [trace_smul, trace_sum]
    simp only [a,Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℝ]
    exact inv_smul_smul₀ pn.ne' c
  have diff : T D - D = f n - ρ := by
    unfold D
    rw [map_sum, ← Finset.sum_sub_distrib]
    simp only [step,Finset.sum_range_sub]
    rfl
  have low : ‖T ρ - ρ‖ ≤ ‖T ((n:ℝ)⁻¹ • D) - (n:ℝ)⁻¹ • D‖ := hmin hav
  rw [map_smul, ← smul_sub, diff, norm_smul, Real.norm_of_nonneg (by positivity),
    le_inv_mul_iff₀ pn] at low
  have bound (i : ℕ) : ‖f i‖ ≤ c.re := (psdBound (mem i).1).trans_eq (congrArg Complex.re (mem i).2)
  have br : ‖ρ‖ ≤ c.re := bound 0
  linarith [(div_lt_iff₀ hp).mp hn, norm_sub_le (f n) ρ, bound n]

end CatSepAnchor
