import QuantumSpectral.PhaseExampleGrid

/-! Each initial segment has an exact finite prior. Every fixed finite support
fails at a block whose length is the number of listed phases. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

private def phaseColumn (n : ℕ) (z : ℂ) : Matrix (Fin (2^n)) (Fin 1) ℂ :=
  Matrix.of fun i _ => phaseVector n z i

private theorem phase_gram (n : ℕ) (z : ℂ) :
    phaseColumn n z * (phaseColumn n z)ᴴ = matTensorPow (phaseState z) n := by
  rw [phase_tensor]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_one, conjTranspose_apply, phaseColumn,
    of_apply, vecMulVec_apply, Pi.star_apply]

theorem phase_blocks (N : ℕ) :
    ∃ p : Fin (N+1) → Circle, ∃ w : Fin (N+1) → ℝ, Prior w ∧
      ∀ n : ℕ, n ≤ N → MixedDom (phaseFamily ∘ p) (phaseState 0) n w := by
  obtain ⟨p,w,hw,h⟩ := phase_grid N
  refine ⟨p,w,hw,fun n hn => ?_⟩
  have avg : ∑ i, w i • phaseColumn n (p i) = phaseColumn n 0 := by
    ext j k
    simp only [Matrix.sum_apply, Matrix.smul_apply, phaseColumn, of_apply, phaseVector]
    exact h _ ((phase_weight_le n j).trans hn)
  have le := jensen_matrix w hw (fun i => phaseColumn n (p i)) (phaseColumn n 0) avg
  simp only [phase_gram] at le
  exact le

private theorem kill_one (z : Circle) :
    ∃ f : Space 2 → ℝ, Trial 2 1 f ∧ f (phaseState 0) = 1 ∧ f (phaseFamily z) = 0 := by
  let v : Fin 2 → ℂ := ![-star (z:ℂ),1]
  let T := vecMulVec v (star v)
  have hp : T.PosSemidef := posSemidef_vecMulVec_self_star v
  have kill : phaseFamily z * T = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, phaseFamily, phaseState, T,
      vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp [v]
    ring
  refine ⟨fun X => expectation X T,
    ⟨_,tensor_positive hp 1,fun Z _ => ?_⟩,?_,?_⟩
  · change expectation Z T = _
    rw [expectation, expectation, ← word_mul, matTensorPow_trace, pow_one]
  · simp only [expectation, Matrix.trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      phaseState, T, vecMulVec_apply, Pi.star_apply]
    simp [v, RCLike.star_def, Complex.conj_mul']
  · change expectation (phaseFamily z) T = _
    rw [expectation, kill, trace_zero, Complex.zero_re]

theorem phase_kill {k : ℕ} (p : Fin k → Circle) :
    ∃ f : Space 2 → ℝ, Trial 2 k f ∧ f (phaseState 0) = 1 ∧
      ∀ i, f (phaseFamily (p i)) = 0 := by
  induction k with
  | zero => exact ⟨_, empty_trial 2, rfl, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨f,hf,a,b⟩ := ih (fun i => p i.succ)
    obtain ⟨g,hg,c,d⟩ := kill_one (p 0)
    refine ⟨_, trial_mul hf hg, ?_, ?_⟩
    · simp only [a,c,mul_one]
    · intro i
      cases i using Fin.cases with
      | zero => exact (congrArg (_ * ·) d).trans (mul_zero _)
      | succ j => exact (congrArg (· * _) (b j)).trans (zero_mul _)

theorem phase_minimum {k N : ℕ} (p : Fin k → Circle) (w : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (d : MixedDom (phaseFamily ∘ p) (phaseState 0) N w) :
    N+1 ≤ k := by
  by_contra! h
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ h)
  obtain ⟨f,hf,a,b⟩ := phase_kill p
  have h := (mixed_iff_trials (A := phaseFamily ∘ p) (fun i => phase_positive (p i))
    (phase_positive 0) hw).mp d _ (trial_mul hf (trial_trace 2 l))
  simp only [a, phase_center_trace, Complex.one_re, one_pow, one_mul, Function.comp_apply, b,
    zero_mul, mul_zero, Finset.sum_const_zero] at h
  exact one_pos.not_ge h

theorem phase_failure {k : ℕ} (p : Fin k → Circle) (w : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) : ¬ MixedDom (phaseFamily ∘ p) (phaseState 0) k w :=
  fun d => (Nat.lt_irrefl k) (phase_minimum p w hw d)

end QuantumSpectral
