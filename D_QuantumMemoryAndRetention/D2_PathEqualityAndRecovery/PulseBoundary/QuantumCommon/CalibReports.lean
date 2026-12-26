import QuantumCommon.Select
import QuantumCommon.CalibFinal

/-! From finitely many support-sensitive tests to exact preparation. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory Filter Topology
variable {τ ι ο : Type} [Fintype τ] [DecidableEq τ] [Fintype ι] [DecidableEq ι]
    [Fintype ο] [DecidableEq ο]

def prependReport (t : τ) (p : τ → ℝ) (P : Matrix τ τ ℝ) : Matrix τ τ ℝ :=
  Matrix.of fun i j => (if j = t then p i else 0) + (1-p i) * P i j

theorem prepend_total (t : τ) (p : τ → ℝ) (P : Matrix τ τ ℝ) (f : τ → ℝ)
    (h : ∀ i, (∑ j, P i j) + f i = 1) (i : τ) :
    (∑ j, prependReport t p P i j) + (1-p i)*f i = 1 := by
  simp only [prependReport, Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← Finset.mul_sum]
  rw [add_assoc, ← mul_add, h, mul_one]
  ring

omit [Fintype ο] [DecidableEq ο] in
theorem prepend_output (t : τ) (p : τ → ℝ) (P : Matrix τ τ ℝ) (f : τ → ℝ)
    (B F : τ → Matrix ο ο ℂ) (i : τ) :
    (∑ j, (prependReport t p P i j : ℂ) • B j) + (((1-p i)*f i : ℝ) : ℂ) • F i =
    (p i : ℂ) • B t + ((1-p i : ℝ) : ℂ) •
      ((∑ j, (P i j : ℂ) • B j) + (f i : ℂ) • F i) := by
  have h : (∑ j, ((if j = t then p i else 0 : ℝ) : ℂ) • B j) = (p i : ℂ) • B t := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  simp only [prependReport, Matrix.of_apply, Complex.ofReal_add, Complex.ofReal_mul,
    add_smul, Finset.sum_add_distrib, h, smul_add, Finset.smul_sum, smul_smul, add_assoc]

theorem report_stages {X : τ → Matrix ι ι ℂ} {Y F : τ → Matrix ο ο ℂ}
    (hF : Prepared X F)
    (hB : ∀ B : Matrix ο ο ℂ, IsQuantumState B → Prepared X (fun _ => B))
    (p : τ → ℕ → τ → ℝ) (hp : ∀ t n, Selectable X (p t n))
    (hl : ∀ t i, Tendsto (fun n => p t n i) atTop (𝓝 (if i = t then 1 else 0)))
    (hm : ∀ t n i, p t n i ≠ 0 →
      LinearMap.range (Y t).mulVecLin ≤ LinearMap.range (Y i).mulVecLin)
    (S : Finset τ) :
    ∃ (P : ℕ → Matrix τ τ ℝ) (f : ℕ → τ → ℝ),
      (∀ i j, Tendsto (fun n => P n i j) atTop (𝓝 (if i ∈ S then (1 : Matrix τ τ ℝ) i j else 0))) ∧
      (∀ i, Tendsto (fun n => f n i) atTop (𝓝 (if i ∈ S then 0 else 1))) ∧
      (∀ n i, (∑ j, P n i j) + f n i = 1) ∧
      (∀ n i j, P n i j ≠ 0 →
        LinearMap.range (Y j).mulVecLin ≤ LinearMap.range (Y i).mulVecLin) ∧
      ∀ n (B : τ → Matrix ο ο ℂ), (∀ i, IsQuantumState (B i)) →
        Prepared X (fun i => (∑ j, (P n i j : ℂ) • B j) + (f n i : ℂ) • F i) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ _ => 1, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      simp
    · intro i
      simp
    · simp
    · simp
    · intro n B _
      simpa using hF
  | @insert t S _ ih =>
    obtain ⟨P,f,hpP,hpf,hpf1,hmask,hprep⟩ := ih
    refine ⟨fun n => prependReport t (p t n) (P n), fun n i => (1-p t n i)*f n i,
      ?_, ?_, fun n => prepend_total _ _ _ _ (hpf1 n), ?_, ?_⟩
    · intro i j
      have g := ((hl t i).const_sub 1).mul (hpP i j)
      by_cases h1 : j = t
      · subst j
        by_cases h2 : i = t
        · subst i
          simpa [prependReport] using (hl t t).add g
        · simpa [prependReport, h2] using (hl t i).add g
      · by_cases h2 : i = t
        · subst i
          simpa [prependReport, h1, Matrix.one_apply, Ne.symm h1] using g
        · simpa [prependReport, h1, h2] using g
    · intro i
      by_cases h : i = t <;>
        simpa [h] using ((hl t i).const_sub 1).mul (hpf i)
    · intro n i j h
      by_contra hle
      have he : P n i j = 0 := not_ne_iff.mp (mt (hmask n i j) hle)
      by_cases hj : j = t
      · subst j
        have hzero : p t n i = 0 := not_ne_iff.mp (mt (hm t n i) hle)
        exact h (by simp [prependReport, he, hzero])
      · exact h (by simp [prependReport, he, hj])
    · intro n B hb
      simp only [prepend_output]
      exact hp t n (hB (B t) (hb t)) (hprep n B hb)

theorem prepare_from_reports {X : τ → Matrix ι ι ℂ} {Y F : τ → Matrix ο ο ℂ}
    (hy : ∀ i, IsQuantumState (Y i)) (hf : ∀ i, IsQuantumState (F i))
    (hs : ∀ i, LinearMap.range (F i).mulVecLin ≤ LinearMap.range (Y i).mulVecLin)
    (hF : Prepared X F)
    (hB : ∀ B : Matrix ο ο ℂ, IsQuantumState B → Prepared X (fun _ => B))
    (p : τ → ℕ → τ → ℝ) (hp : ∀ t n, Selectable X (p t n))
    (hl : ∀ t i, Tendsto (fun n => p t n i) atTop (𝓝 (if i = t then 1 else 0)))
    (hm : ∀ t n i, p t n i ≠ 0 →
      LinearMap.range (Y t).mulVecLin ≤ LinearMap.range (Y i).mulVecLin) :
    Prepared X Y := by
  obtain ⟨P,f,hpP,hpf,hpf1,hmask,hprep⟩ :=
    report_stages hF hB p hp hl hm Finset.univ
  have hP : Tendsto P atTop (𝓝 1) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => by simpa using hpP i j))
  obtain ⟨n,B,hb,_,he⟩ :=
    (eventual_calibration hy hf hs hP (fun i => by simpa using hpf i) hpf1 hmask).exists
  have eq : (fun i => (∑ j, (P n i j : ℂ) • B j) + (f n i : ℂ) • F i) = Y := funext he
  exact eq ▸ hprep n B hb

end QuantumCommon
