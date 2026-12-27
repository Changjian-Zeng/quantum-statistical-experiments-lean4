import RowSupport.AnchorChannel
import QuantumCommon.MeanFrameDistanceBase

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder

def anchorAverage : Fin 3 → Fin 3 → ℝ :=
  ![![1,0,0], ![4/5,1/10,1/10], ![4/5,1/10,1/10]]

def anchorReadout : Fin 3 → Fin 3 → ℝ :=
  ![![1,0,0], ![1,0,0], ![3/5,1/5,1/5]]

def anchorApprox (i : Fin 3) : Sq (Fin 3) := diagonal (fun j => (anchorAverage i j : ℂ))

theorem anchor_average_formula (i j : Fin 3) :
    ∑ k, anchorReadout k j * anchorSource i k = anchorAverage i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [anchorReadout, anchorAverage, anchorSource, Fin.sum_univ_three]

theorem anchor_average_exact : Exact anchorInput anchorApprox := by
  have ht (a b : Fin 3) : 0 ≤ anchorReadout a b := by
    fin_cases a <;> fin_cases b <;> norm_num [anchorReadout]
  have hs (a : Fin 3) : ∑ b, anchorReadout a b = 1 := by
    fin_cases a <;> norm_num [anchorReadout, Fin.sum_univ_three]
  obtain ⟨Φ,hΦ⟩ := QuantumErasure.stochastic_channel (fun b a => anchorReadout a b)
    (fun b a => ht a b) hs
  refine ⟨Φ,fun i => ?_⟩
  have e := hΦ (anchorSource i)
  simp only [anchor_average_formula] at e
  exact e

theorem anchor_average_state (i : Fin 3) : IsQuantumState (anchorApprox i) := by
  obtain ⟨Φ,hΦ⟩ := anchor_average_exact
  rw [← hΦ i]
  exact ⟨Φ.apply_posSemidef (anchor_input_state i).1,
    (Φ.apply_trace _).trans (anchor_input_state i).2⟩

theorem anchor_average_scalar (f : Fin 3 → ℝ)
    (lo : ∀ a, 0 ≤ f a) (hi : ∀ a, f a ≤ 1) (i : Fin 3) :
    (∑ j, anchorAverage i j * f j) - (∑ j, anchorTarget i j * f j) ≤ 1/50 := by
  fin_cases i <;> norm_num [anchorAverage,anchorTarget,Fin.sum_univ_three] <;>
    linarith only [lo 1,lo 2,hi 1,hi 2]

theorem anchor_diagonal_pair (p q : Fin 3 → ℝ) (E : Sq (Fin 3)) :
    ((diagonal (fun j => (p j : ℂ)) - diagonal (fun j => (q j : ℂ))) * E).trace.re =
      (∑ j, p j * (E j j).re) - (∑ j, q j * (E j j).re) := by
  have tr (u : Fin 3 → ℝ) :
      (diagonal (fun j => (u j : ℂ)) * E).trace.re = ∑ j, u j * (E j j).re := by
    rw [Matrix.trace, Complex.re_sum]
    simp only [diag_apply, diagonal_mul, Complex.re_ofReal_mul]
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re, tr p, tr q]

theorem anchor_average_test (E : Sq (Fin 3)) (he : BinaryEffect E) (i : Fin 3) :
    ((anchorApprox i - anchorGoal i) * E).trace.re ≤ 1/50 := by
  have lo (a : Fin 3) : 0 ≤ (E a a).re := (Complex.nonneg_iff.mp he.1.diag_nonneg).1
  have hi (a : Fin 3) : (E a a).re ≤ 1 := by
    have ht := (Complex.nonneg_iff.mp (he.2.diag_nonneg (i := a))).1
    simpa [sub_nonneg] using ht
  exact (anchor_diagonal_pair (anchorAverage i) (anchorTarget i) E).trans_le
    (anchor_average_scalar (fun a => (E a a).re) lo hi i)

theorem anchor_average_error {A B : Sq (Fin 3)} (ha : IsQuantumState A) (hb : IsQuantumState B)
    (h : ∀ E, BinaryEffect E → ((A-B)*E).trace.re ≤ 1/50) :
    traceDist A B ha.1.1 hb.1.1 ≤ 1/50 := by
  obtain ⟨E,he,_,opt⟩ := frame_trace_optimum ha.1.1 hb.1.1 (ha.2.trans hb.2.symm)
  exact opt.symm.trans_le (h E he)

/-- The channel reports zero except for the third input letter, on which it
prepares the distribution with masses three fifths, one fifth, one fifth. -/
theorem anchor_approximation :
    ∃ (Z : Fin 3 → Sq (Fin 3)) (hz : ∀ i, IsQuantumState (Z i)),
      Z 0 = anchorGoal 0 ∧
      (∀ i, traceDist (Z i) (anchorGoal i) (hz i).1.1 (anchor_goal_state i).1.1 ≤ 1/50) ∧
      Exact anchorInput Z := by
  have h0 : anchorAverage 0 = anchorTarget 0 := by
    funext j
    fin_cases j <;> norm_num [anchorAverage,anchorTarget]
  have zero : anchorApprox 0 = anchorGoal 0 :=
    congrArg (fun p : Fin 3 → ℝ => diagonal (fun j => (p j : ℂ))) h0
  refine ⟨anchorApprox,anchor_average_state,zero,?_,anchor_average_exact⟩
  intro i
  exact anchor_average_error (anchor_average_state i) (anchor_goal_state i)
    (fun E he => anchor_average_test E he i)

end QuantumCommon
