import QuantumSpectral.ShearBoundary
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Set ZeroInterDuality

theorem tensor_monotone {X Y : Space m} (hx : X.PosSemidef) (h : X ≤ Y) (n : ℕ) :
    matTensorPow X n ≤ matTensorPow Y n := by
  have hy := hx.nonneg.trans h
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change matTensor (matTensorPow X n) X ≤ matTensor (matTensorPow Y n) Y
    refine le_trans (b := matTensor (matTensorPow Y n) X) ?_ ?_
    · rw [Matrix.le_iff]
      convert tensor_pair_positive (Matrix.le_iff.mp ih) hx using 1
      ext i j
      simp [matTensor_apply,sub_mul]
    · rw [Matrix.le_iff]
      convert tensor_pair_positive (tensor_positive (Matrix.nonneg_iff_posSemidef.mp hy) n)
        (Matrix.le_iff.mp h) using 1
      ext i j
      simp [matTensor_apply,mul_sub]

theorem Trial.scaling {n : ℕ} {f : Space m → ℝ} (hf : Trial m n f) {X : Space m}
    (hx : X.PosSemidef) {t : ℝ} (ht : 0 ≤ t) : f (t • X) = t^n * f X := by
  obtain ⟨T,_,e⟩ := hf
  rw [e _ (hx.smul ht), e _ hx, scalar_word, expectation, expectation, Matrix.smul_mul,
    trace_smul,Complex.smul_re,smul_eq_mul]

theorem Trial.order {n : ℕ} {f : Space m → ℝ} (hf : Trial m n f) {X Y : Space m}
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (h : X ≤ Y) : f X ≤ f Y := by
  obtain ⟨T,ht,e⟩ := hf
  rw [e _ hx,e _ hy]
  exact (test_order (tensor_positive hx n) (tensor_positive hy n)).mp (tensor_monotone hx h n) T ht

private def quad (Z : Space m) (v : Fin m → ℂ) := (star v ⬝ᵥ (Z *ᵥ v)).re

private theorem quad_nonneg {Z : Space m} (her : Z.IsHermitian)
    (h : ∀ v : Fin m → ℂ, ‖v‖ = 1 → 0 < quad Z v) : Z.PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨her,fun v => ?_⟩
  by_cases vz : v = 0
  · simp [vz]
  have hn := norm_pos_iff.mpr vz
  let d := ‖v‖⁻¹
  have hv := h (d • v) (by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
    inv_mul_cancel₀ hn.ne'])
  have hp : 0 < d := inv_pos.mpr hn
  have he : (star v ⬝ᵥ (Z *ᵥ v)).im = 0 := by
    have e : star (star v ⬝ᵥ (Z *ᵥ v)) = star v ⬝ᵥ (Z *ᵥ v) := by
      conv => rhs; rw [star_dotProduct, star_mulVec,her.eq,← dotProduct_mulVec]
    have b := congrArg Complex.im e
    simp only [RCLike.star_def,Complex.conj_im] at b
    linarith
  rw [Complex.nonneg_iff]
  refine ⟨?_,he.symm⟩
  simp only [quad,star_smul,star_trivial,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
    Complex.smul_re,smul_eq_mul] at hv
  exact le_of_not_gt fun hn => hv.not_ge
    (mul_nonpos_of_nonneg_of_nonpos hp.le (mul_nonpos_of_nonneg_of_nonpos hp.le hn.le))

variable {K : Type} [TopologicalSpace K] [CompactSpace K] {A : K → Space m}

set_option maxHeartbeats 900000 in
theorem finite_cross_net (ka : Continuous A) (ha : ∀ i, (A i).PosSemidef)
    (B : K → Space m) (hb : ∀ i, (B i).PosSemidef) (gap : ∀ x, (B x - A x).PosDef) :
    ∃ s : Finset K, ∀ y, ∃ x ∈ s, A y ≤ B x := by
  let V := Metric.sphere (0 : Fin m → ℂ) 1
  let W (x : K) := {p : K × V | quad (B x - A p.1) p.2 ≤ 0}
  let U (x : K) := (Prod.fst '' W x)ᶜ
  have op (x) : IsOpen (U x) := by
    refine isOpen_compl_iff.mpr (isClosedMap_fst_of_compactSpace (W x) ?_)
    apply isClosed_le _ continuous_const
    have hv : Continuous (fun p : K × V => (p.2 : Fin m → ℂ)) :=
      continuous_subtype_val.comp continuous_snd
    have ha' : Continuous (fun p : K × V => A p.1) := ka.comp continuous_fst
    unfold quad dotProduct
    simp only [Matrix.mulVec,dotProduct,Pi.star_apply, Matrix.sub_apply]
    have vc (i : Fin m) : Continuous (fun p : K × V => (p.2 : Fin m → ℂ) i) :=
      (continuous_apply i).comp hv
    have ac (i j : Fin m) : Continuous (fun p : K × V => A p.1 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp ha')
    exact Complex.continuous_re.comp (continuous_finsetSum _ (fun i _ =>
      (vc i).star.mul (continuous_finsetSum _ (fun j _ =>
        (continuous_const.sub (ac i j)).mul (vc j)))))
  have cover (x) : x ∈ U x := by
    rintro ⟨⟨y,v⟩,b,e⟩
    change y = x at e
    subst y
    have vn : (v : Fin m → ℂ) ≠ 0 := by
      have e : ‖(v : Fin m → ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
      exact norm_ne_zero_iff.mp (e.trans_ne one_ne_zero)
    exact (Complex.pos_iff.mp ((gap x).dotProduct_mulVec_pos vn)).1.not_ge b
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U op
    (fun x _ => mem_iUnion.mpr ⟨x,cover x⟩)
  refine ⟨s,fun y => ?_⟩
  obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
  refine ⟨x,hx,Matrix.le_iff.mpr (quad_nonneg
    ((hb x).isHermitian.sub (ha y).isHermitian) ?_)⟩
  intro v hv
  exact lt_of_not_ge fun b => hy ⟨(y,⟨v,mem_sphere_zero_iff_norm.mpr hv⟩),b,rfl⟩

theorem finite_order_net (ka : Continuous A) (ha : ∀ i, (A i).PosDef)
    {t : ℝ} (ht : 0 < t) (lt : t < 1) :
    ∃ s : Finset K, ∀ y, ∃ x ∈ s, t • A y ≤ A x := by
  apply finite_cross_net (A := fun x => t • A x) (ka.const_smul t) (fun x => ((ha x).smul ht).posSemidef) A
    (fun x => (ha x).posSemidef)
  intro x
  simpa only [sub_smul,one_smul] using (ha x).smul (sub_pos.mpr lt)

end QuantumSpectral