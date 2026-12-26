import DecisionChannel
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {I H K : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype K] [DecidableEq K]

def error (X : I → Mat H) (M : Test I H) (i : I) := 1 - (M.op i * X i).trace.re

variable {X : I → Mat H} {Y : I → Mat K}
  (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))

def residual (P : CPTPMap H K) (i : I) := Y i - P.apply (X i)

omit [Fintype I] [DecidableEq I] in
include hx hy in
theorem residual_hermitian (P : CPTPMap H K) (i : I) :
    (residual (Y := Y) (X := X) P i).IsHermitian :=
  (hy i).1.isHermitian.sub (P.apply_posSemidef (hx i).1).isHermitian

def loss (P : CPTPMap H K) (i : I) :=
  (∑ a, |(residual_hermitian hx hy P i).eigenvalues a|) / 2

omit [Fintype I] [DecidableEq I] in
theorem loss_nonneg (P : CPTPMap H K) (i : I) : 0 ≤ loss hx hy P i := by
  unfold loss
  positivity

include hx in
omit [DecidableEq I] in
theorem error_nonneg (M : Test I H) (i : I) : 0 ≤ error X M i :=
  sub_nonneg.mpr ((M.effect i).prob (hx i)).2

omit [DecidableEq I] in
theorem pull_bound (P : CPTPMap H K) (M : Test I K) :
    ∃ N : Test I H, ∀ i, error X N i ≤ error Y M i + loss hx hy P i := by
  obtain ⟨N,hN⟩ := pull P M
  refine ⟨N, fun i => ?_⟩
  have ht : (Y i).trace.re = (P.apply (X i)).trace.re := by rw [P.apply_trace,(hy i).2,(hx i).2]
  have he : waveError (Y i) (P.apply (X i)) (loss hx hy P i) :=
    wave_error_half (residual_hermitian hx hy P i) ht le_rfl
  have v := he _ (M.pos i) (sub_nonneg.mp (M.effect i).2.nonneg)
  unfold error
  rw [hN]
  linarith

theorem prepare_bound (M : Test I H) :
    ∃ P : CPTPMap H K, (∀ r, (P.kraus r).rank ≤ 1) ∧
      ∀ i, loss hx hy P i ≤ error X M i := by
  obtain ⟨P,hp,hP⟩ := measure_prepare M Y hy
  refine ⟨P,hp,fun i => ?_⟩
  have ht : (Y i).trace.re = (P.apply (X i)).trace.re := by rw [P.apply_trace,(hy i).2,(hx i).2]
  apply spin_half_of_part (Y i) (P.apply (X i)) (residual_hermitian hx hy P i) ht
  let a := (M.op i * X i).trace
  have ht' : 0 ≤ 1 - a := by
    rw [show a = ((M.op i * X i).trace.re : ℂ) from (M.effect i).trace_real (hx i)]
    exact Complex.nonneg_iff.mpr ⟨error_nonneg hx M i, by simp⟩
  refine ⟨(1-a) • Y i,(hy i).1.smul ht',?_,?_⟩
  · simp [trace_smul, (hy i).2, a,error]
  · have hle : a • Y i ≤ P.apply (X i) := by
      rw [hP]
      exact Finset.single_le_sum
        (fun j _ => ((hy j).1.smul (positive_trace_product (M.pos j) (hx i).1).1).nonneg)
        (Finset.mem_univ i)
    calc
      Y i = a • Y i + (1-a) • Y i := by rw [← add_smul, add_sub_cancel, one_smul]
      _ ≤ _ := add_le_add_left hle _

abbrev Restricted (H K : Type) [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] (k : ℕ) :=
  {P : CPTPMap H K // ∀ r, (P.kraus r).rank ≤ k}

theorem simultaneous {k : ℕ} (hk : 1 ≤ k) :
    (∀ M : Test I H, ∃ P : Restricted H K k, ∀ i, loss hx hy P.val i ≤ error X M i) ∧
    (∀ P : Restricted H K k, ∀ M : Test I K, ∃ N : Test I H,
      ∀ i, error X N i ≤ error Y M i + loss hx hy P.val i) := by
  refine ⟨fun M => ?_, fun P => pull_bound hx hy P.val⟩
  obtain ⟨P,hp,e⟩ := prepare_bound hx hy M
  exact ⟨⟨P, fun r => (hp r).trans hk⟩,e⟩

end MultipleDecisions
