import QuantumCommon.MeanTrace
import QuantumCommon.MeanFrameUnique
import QuantumCommon.MaskPrepareBase

/-! Nonorthogonal unit columns define a preparation channel on a
classical input basis. A single channel handles all the real
diagonals, and therefore every value of the same operator path. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1400000

variable {I : Type} [Fintype I] [DecidableEq I] {V : Sq I} {a b : I → ℝ}

theorem mean_label_state (hv : ∀ i, colMass V i = 1) (i : I) :
    IsQuantumState (V * letterState i * Vᴴ) := by
  refine ⟨(letter_state i).1.mul_mul_conjTranspose_same V,?_⟩
  rw [trace_mul_comm,← Matrix.mul_assoc,letterState,trace]
  simp only [diag_apply,Matrix.mul_diagonal]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl,mul_one]
    have h := Matrix.posSemidef_conjTranspose_mul_self V
    exact Complex.ext (hv i) (Complex.nonneg_iff.mp (h.diag_nonneg (i:=i))).2.symm
  · intro j _ h
    rw [ite_eq_right (Ne.symm h),mul_zero]
  · simp

theorem mean_label_channel (hv : ∀ i, colMass V i = 1) :
    ∃ T : CPTPMap I I, ∀ a : I → ℝ,
      T.apply (diagonal (fun i => (a i : ℂ))) = pairField V a := by
  apply (diagonal_exact_iff (fun a : I → ℝ => fun i => (a i : ℂ))
    (fun a => pairField V a)).mpr
  refine ⟨fun i => V * letterState i * Vᴴ,mean_label_state hv,?_⟩
  intro a
  have e : ∑ i, (a i : ℂ) • letterState i = diagonal (fun i => (a i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.sum_apply,letterState]
    · simp [Matrix.sum_apply,letterState,h]
  rw [pairField,← e,Matrix.mul_sum,Matrix.sum_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul]

theorem mean_label_paths (hv : IsUnit V) (hc : ∀ i, colMass V i = 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    let X := diagonal (fun i => (a i : ℂ))
    let Y := diagonal (fun i => (b i : ℂ))
    ∃ T : CPTPMap I I, T.apply X = pairField V a ∧ T.apply Y = pairField V b ∧
      (∀ s M, HasMean X Y s M →
        HasMean (pairField V a) (pairField V b) s (T.apply M)) ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1,
        commonProfile X Y s = commonProfile (pairField V a) (pairField V b) s := by
  intro X Y
  obtain ⟨T,hT⟩ := mean_label_channel hc
  have hm (s : ℝ) (M : Sq I) (h : HasMean X Y s M) :
      HasMean (pairField V a) (pairField V b) s (T.apply M) := by
    have h' : HasMean X Y s (operatorPath (1 : Sq I) a b s) :=
      ⟨1,a,b,isUnit_one,ha,hb,by simp [pairField,X],by simp [pairField,Y],rfl⟩
    refine ⟨V,a,b,hv,ha,hb,rfl,rfl,?_⟩
    rw [hasMean_unique h h']
    simp [operatorPath,pairField,hT]
  refine ⟨T,hT a,hT b,hm,?_⟩
  intro s hs
  have h' : HasMean X Y s (operatorPath (1 : Sq I) a b s) :=
    ⟨1,a,b,isUnit_one,ha,hb,by simp [pairField,X],by simp [pairField,Y],rfl⟩
  rw [← hasMean_trace h' hs,← hasMean_trace (hm s _ h') hs,T.apply_trace]

end QuantumCommon
