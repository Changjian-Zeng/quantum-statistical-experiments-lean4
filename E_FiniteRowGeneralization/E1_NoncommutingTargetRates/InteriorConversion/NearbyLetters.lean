import LocalOutput

/-! A fixed input length suffices to prepare faithful rows throughout a
neighborhood of an injective source. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {Y : ι → Sq J}

private def readBasis (Z : ι → Sq ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (Z i j j).re

omit [DecidableEq ι] in
private theorem readBasis_total {Z : ι → Sq ι} (hz : ∀ i, IsQuantumState (Z i)) (i : ι) :
    (∑ j, readBasis Z i j) + (0 : ℝ) = 1 := by
  simpa [readBasis, Matrix.trace, Complex.re_sum] using congrArg Complex.re (hz i).2

private theorem readBasis_output {Z : ι → Sq ι} (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (Y i)) : Exact Z (reportMix (readBasis Z) Y) := by
  open scoped Kronecker in
    let H := ∑ a, letterState a ⊗ₖ Y a
    have he (a b : ι) (s t : J) : H (a,s) (b,t) = if a = b then Y a s t else 0 := by
      by_cases h : a = b
      · subst b
        simp [H,Matrix.sum_apply,letterState,ite_mul]
      · simp [H,Matrix.sum_apply,letterState,h]
    apply (exact_iff_choi_sdp _ _).mpr
    refine ⟨H,Matrix.posSemidef_sum _ (fun a _ =>
      (letter_state a).1.kronecker (hy a).1),?_,?_⟩
    · intro a b
      by_cases h : a = b
      · subst b
        simp only [he,ite_true]
        exact (hy a).2
      · simp [he,h]
    intro i s t
    have hd (a : ι) : (readBasis Z i a : ℂ) = Z i a a :=
      Complex.ext rfl (Complex.nonneg_iff.mp ((hz i).1.diag_nonneg (i := a))).2
    simp [he,reportMix,Matrix.sum_apply,hd,mul_ite]

variable [Nonempty J]

/-- Measuring in the basis gives a real report matrix near the identity.
The inverse sends the prescribed faithful outputs to positive matrices. -/
theorem exact_near_letters (hy : ∀ i, IsFaithfulState (Y i)) :
    ∀ᶠ Z in 𝓝 (letterState : ι → Sq ι), (∀ i, IsQuantumState (Z i)) → Exact Z Y := by
  have hm : Tendsto (readBasis (ι := ι)) (𝓝 letterState) (𝓝 1) := by
    have h : Continuous (readBasis (ι := ι)) := by
      apply continuous_matrix
      intro i j
      simp only [readBasis, Matrix.of_apply]
      fun_prop
    have he : readBasis (letterState : ι → Sq ι) = 1 := by
      ext i j
      by_cases e : i = j <;> simp [readBasis,letterState,Matrix.one_apply,e]
    exact he ▸ h.tendsto letterState
  have hdet : Tendsto (fun Z : ι → Sq ι => (readBasis Z).det) (𝓝 letterState) (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_id.matrix_det.continuousAt.tendsto.comp hm)
  have hi : ContinuousAt (Ring.inverse : ℝ → ℝ) (1 : Matrix ι ι ℝ).det := by
    rw [Matrix.det_one,Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have hlim : Tendsto (fun Z : ι → Sq ι => (readBasis Z)⁻¹) (𝓝 letterState) (𝓝 1) := by
    simpa [Function.comp_def] using (continuousAt_matrix_inv _ hi).tendsto.comp hm
  have hp (j : ι) :
      ∀ᶠ Z in 𝓝 (letterState : ι → Sq ι), (reportMix (readBasis Z)⁻¹ Y j).PosDef := by
    apply stable_positive (hy j).1
    · exact Eventually.of_forall fun Z => by
        simp [reportMix, IsHermitian, Matrix.conjTranspose_sum,
          show ∀ i, (Y i)ᴴ = Y i from fun i => (hy i).1.isHermitian.eq]
    · have h : Continuous (fun P : Matrix ι ι ℝ => reportMix P Y j) := by
        unfold reportMix
        fun_prop
      simpa only [Function.comp_def,report_mix_id] using (h.tendsto _).comp hlim
  filter_upwards [hdet.eventually (lt_mem_nhds zero_lt_one), eventually_all.mpr hp]
    with Z hd hpos hz
  have hu : IsUnit (readBasis Z).det := isUnit_iff_ne_zero.mpr (ne_of_gt hd)
  have hs (i : ι) := (hy i).isQuantumState
  have htr (i : ι) : (reportMix (readBasis Z)⁻¹ Y i).trace = 1 := by
    simpa [calibratedRows] using
      calibration_trace (readBasis Z) (fun _ => 0) hs hs hu (readBasis_total hz) i
  have he := readBasis_output hz (Y := reportMix (readBasis Z)⁻¹ Y)
    (fun i => ⟨(hpos i).posSemidef,htr i⟩)
  rwa [report_mix_mul,Matrix.mul_nonsing_inv _ hu,report_mix_id] at he

variable [Nonempty ι] {α : Type} {l : Filter α} {X : ι → Sq I} {A : α → ι → Sq I}

/-- The block length is chosen before varying the source. -/
theorem nearby_faithful_preparation (hx : ∀ i, IsQuantumState (X i))
    (hi : Function.Injective X) (hy : ∀ i, IsFaithfulState (Y i))
    (hs : ∀ᶠ x in l, ∀ i, IsQuantumState (A x i))
    (hc : ∀ i, Tendsto (fun x => A x i) l (𝓝 (X i))) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ x in l, Exact (fun i => tensorPowerMat (A x i) c) Y := by
  let R (t : ℝ) (i : ι) := t • noisyLetter i + (1-t) • letterState i
  have hr : Tendsto R (𝓝[>] 0) (𝓝 letterState) :=
    tendsto_pi_nhds.mpr (fun i => blend_limit _ _)
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,ht,he⟩ := (ht.and (hr.eventually (exact_near_letters hy).eventually_nhds)).exists
  have hf (i : ι) : IsFaithfulState (R t i) :=
    ⟨((noisy_letter_faithful i).1.smul ht.1).add_posSemidef
      ((letter_state i).1.smul (sub_nonneg.mpr ht.2.le)),
      (mixture_state (noisy_letter_faithful i).isQuantumState (letter_state i) ht).2⟩
  obtain ⟨c,hc',F,hF⟩ := faithful_preparation hx hf (fun _ _ e => congrArg _ (hi e))
  let Z (x : α) (i : ι) := F.apply (tensorPowerMat (A x i) c)
  have hz : Tendsto Z l (𝓝 (R t)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have h : Continuous (fun B : Sq I => tensorPowerMat B c) := by
      apply continuous_matrix
      intro j k
      simp only [tensorPowerMat_apply]
      fun_prop
    rw [← hF i]
    exact (F.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp
      ((h.tendsto _).comp (hc i))
  refine ⟨c,hc',?_⟩
  filter_upwards [hs,hz.eventually he] with x hx' h
  apply exact_trans (Y := Z x) ⟨F,fun _ => rfl⟩
  exact h fun i => F.apply_isQuantumState (tensorPowerMat_isQuantumState (hx' i) c)

theorem nearby_letters (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X)
    (hs : ∀ᶠ x in l, ∀ i, IsQuantumState (A x i))
    (hc : ∀ i, Tendsto (fun x => A x i) l (𝓝 (X i))) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ x in l, Exact (fun i => tensorPowerMat (A x i) c) noisyLetter :=
  nearby_faithful_preparation hx hi noisy_letter_faithful hs hc

end QuantumCommon
