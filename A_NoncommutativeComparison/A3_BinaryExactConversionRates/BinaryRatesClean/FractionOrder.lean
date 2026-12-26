import GridConclusion

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert WordFixed WindowBridge Real MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000

variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype U] [Fintype V] {P : U → Sq I} {Q : V → Sq G} {x : U → ℝ} {y : V → ℝ}
    {X : Sq I} {Y : Sq G} {L : Matrix G I ℂ} {s : ℝ}

theorem zero_fraction {R : U → Sq G} (q : ProjectionFamily Q)
    (r : ∀ i, (R i).PosSemidef) (rt : ∑ i, R i = 1)
    (px : ∀ i, 0 ≤ x i) (py : ∀ j, 0 ≤ y j) (h : binEval R x ≤ binEval Q y)
    (hs : 0 < s) (hu : s < 1) :
    binEval R (fun i => x i ^ s) ≤ binEval Q (fun j => y j ^ s) := by
  obtain ⟨μ, m⟩ := exists_measure_rpow_eq_integral_rpowIntegrand₀₁
    (show s ∈ Set.Ioo (0 : ℝ) 1 from ⟨hs, hu⟩)
  have rep {J : Type} [Fintype J] (A : J → Sq G) (a : J → ℝ) (p : ∀ j, 0 ≤ a j) :
      IntegrableOn (fun t => binEval A (fun j => rpowIntegrand₀₁ s t (a j))) (Set.Ioi 0) μ ∧
      (∫ t in Set.Ioi (0 : ℝ), binEval A (fun j => rpowIntegrand₀₁ s t (a j)) ∂μ) =
        binEval A (fun j => a j ^ s) := by
    have b (j : J) (_ : j ∈ Finset.univ) := (m (a j) (p j)).1.smul_const (A j)
    refine ⟨integrable_finsetSum _ b, ?_⟩
    unfold binEval
    rw [integral_finsetSum _ b]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_smul_const, ← (m _ (p j)).2]
  obtain ⟨ri, re⟩ := rep R x px
  obtain ⟨qi, qe⟩ := rep Q y py
  rw [← re, ← qe]
  apply integral_mono_ae ri qi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have tp : 0 < t := ht
  have shifted : binEval R (fun i => t + x i) ≤ binEval Q (fun j => t + y j) := by
    have a : binEval R (fun i => t + 1 * x i) ≤ binEval Q (fun j => t + 1 * y j) := by
      rw [binEval_affine, binEval_affine, rt, q.total, one_smul, one_smul]
      exact add_le_add_right h _
    simpa only [one_mul] using a
  have inv := WindowBridge.inverse_order q r rt (fun j => add_pos_of_pos_of_nonneg tp (py j))
    (fun i => add_pos_of_pos_of_nonneg tp (px i)) shifted
  have form {J : Type} [Fintype J] (A : J → Sq G) (a : J → ℝ) (e : ∑ j, A j = 1) :
      binEval A (fun j => rpowIntegrand₀₁ s t (a j)) =
        t ^ s • (t⁻¹ • (1 : Sq G) - binEval A (fun j => (t + a j)⁻¹)) := by
    simp only [binEval, rpowIntegrand₀₁, mul_smul, sub_smul]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.smul_sum, e]
  rw [form R x rt, form Q y q.total]
  exact smul_le_smul_of_nonneg_left (sub_le_sub_left inv _) (rpow_nonneg tp.le _)

theorem line_fraction (p : AtSpectrum X x P) (q : AtSpectrum Y y Q)
    (pt : ∑ i, P i = 1) (qt : ∑ j, Q j = 1)
    (k : L * Lᴴ ≤ 1) (h : L * X * Lᴴ ≤ Y) (hs : 0 < s) (hu : s < 1) :
    L * binEval P (fun i => x i ^ s) * Lᴴ ≤ binEval Q (fun j => y j ^ s) := by
  let R : Option U → Sq G := fun a => Option.elim a (1 - L * Lᴴ) fun i => L * P i * Lᴴ
  let a : Option U → ℝ := fun b => Option.elim b 0 x
  have pa : ∀ i, 0 ≤ a i
    | none => le_rfl
    | some i => (p.pos i).le
  have r : ∀ i, (R i).PosSemidef
    | none => Matrix.le_iff.mp k
    | some i => (atAngle_proj_pos (p.herm i) (p.idem i)).mul_mul_conjTranspose_same L
  have rt : ∑ i, R i = 1 := by
    rw [Fintype.sum_option]
    change 1 - L * Lᴴ + (∑ i, L * P i * Lᴴ) = 1
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, pt, Matrix.mul_one, sub_add_cancel]
  have ev (f : ℝ → ℝ) (hf : f 0 = 0) :
      binEval R (fun i => f (a i)) = L * binEval P (fun i => f (x i)) * Lᴴ := by
    simp only [binEval, Fintype.sum_option, R, a, Option.elim, hf, zero_smul, zero_add,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have cmp : binEval R a ≤ binEval Q y := by
    rw [ev (fun z => z) rfl, show binEval P x = X by simpa only [binEval, Complex.coe_smul] using p.expand,
      show binEval Q y = Y by simpa only [binEval, Complex.coe_smul] using q.expand]
    exact h
  have le := zero_fraction ⟨q.herm, q.idem, q.orth, qt⟩ r rt pa (fun j => (q.pos j).le)
    cmp hs hu
  rw [ev (fun z => z ^ s) (zero_rpow hs.ne')] at le
  exact le

end AnchorLift
#print axioms AnchorLift.zero_fraction
#print axioms AnchorLift.line_fraction