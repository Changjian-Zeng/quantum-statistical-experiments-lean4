import QuantumCommon.AltDomain

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


open scoped MatrixOrder Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I]

def altSlice (I : Type) [Fintype I] (d : ℝ) : Set (Sq I) :=
  { C | C.PosSemidef ∧ C.trace = (d : ℂ) }

theorem altSlice_compact (I : Type) [Fintype I] [DecidableEq I] (d : ℝ) :
    IsCompact (altSlice I d) := by
  let B := (d : ℂ) • (1 : Sq I)
  apply (isCompact_closedBall (0 : Sq I) ‖B‖).of_isClosed_subset
  · unfold altSlice
    rw [Set.ofPred_and]
    refine IsClosed.inter ?_ (isClosed_eq continuous_id.matrix_trace continuous_const)
    simp only [← Matrix.nonneg_iff_posSemidef]
    exact isClosed_Ici
  · rintro C ⟨hp,ht⟩
    have hl : C ≤ B := by
      apply (loewnerLE_iff_le C B).mp
      have h := psd_le_trace_re_smul_one hp
      simpa only [B,ht,Complex.ofReal_re] using h
    rw [Metric.mem_closedBall, dist_zero_right]
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hl hp.nonneg

theorem altSlice_convex (I : Type) [Fintype I] (d : ℝ) : Convex ℝ (altSlice I d) := by
  intro C hC D hD a b ha hb hab
  refine ⟨(hC.1.smul ha).add (hD.1.smul hb),?_⟩
  rw [trace_add,trace_smul,trace_smul,hC.2,hD.2,← add_smul,hab,one_smul]

theorem altTrace_nonneg {A C : Sq I} (ha : A.PosSemidef) (hc : C.PosSemidef) :
    0 ≤ (A * C).trace.re := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hc.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  rw [hB,← Matrix.mul_assoc,trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (ha.mul_mul_conjTranspose_same B).trace_nonneg).1

omit [DecidableEq I] in
theorem altTrace_real {A C : Sq I} (ha : A.IsHermitian) (hc : C.IsHermitian) :
    (A * C).trace.im = 0 := by
  have h := trace_conjTranspose (A * C)
  rw [conjTranspose_mul,hc.eq,ha.eq,trace_mul_comm] at h
  have hh := congrArg Complex.im h
  simp only [Complex.star_def,Complex.conj_im] at hh
  linarith

omit [DecidableEq I] in
theorem altSlice_psd {A : Sq I} (ha : A.IsHermitian) {d : ℝ} (hd : 0 < d)
    (h : ∀ C ∈ altSlice I d, 0 ≤ (A * C).trace.re) : A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨ha,fun x => ?_⟩
  let P := Matrix.vecMulVec x (star x)
  have hp : P.PosSemidef := posSemidef_vecMulVec_self_star x
  suffices hz : 0 ≤ (A * P).trace by
    rwa [mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at hz
  by_cases he : P = 0
  · simp [he]
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp hp.trace_nonneg
  have ht : 0 < P.trace.re := lt_of_le_of_ne hr (by
    intro hz
    exact he (hp.trace_eq_zero_iff.mp (Complex.ext hz.symm hi.symm)))
  have ht' : P.trace = (P.trace.re : ℂ) := Complex.ext rfl hi.symm
  have hk := h ((d / P.trace.re) • P) ⟨hp.smul (div_pos hd ht).le,by
    rw [trace_smul,Complex.real_smul,Complex.ofReal_div]
    conv_lhs => rhs; rw [ht']
    exact div_mul_cancel₀ _ (by exact_mod_cast ht.ne')⟩
  rw [Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul] at hk
  exact Complex.nonneg_iff.mpr ⟨nonneg_of_mul_nonneg_right hk (div_pos hd ht),
    (altTrace_real ha hp.isHermitian).symm⟩

end QuantumCommon
