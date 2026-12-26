import BlockDiagMemory.Basic
noncomputable section

namespace LieMemory
open BlockDiagMemory Matrix Real Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A S : Matrix ι ι ℂ}

def tiltedValue (ι : Type) [Fintype ι] (t x : ℝ) : ℝ :=
  (x+t) / (1 + Fintype.card ι * t)

theorem tilted_log_limit {x : ℝ} (ι : Type) [Fintype ι] :
    Tendsto (fun t => x * log (tiltedValue ι t x)) (𝓝[>] 0) (𝓝 (x * log x)) := by
  by_cases h : x = 0
  · simp [h]
  have ht : ContinuousAt (fun t => tiltedValue ι t x) 0 := by
    unfold tiltedValue
    have num : ContinuousAt (fun y : ℝ => x + y) 0 := by fun_prop
    have den : ContinuousAt (fun y : ℝ => 1 + (Fintype.card ι : ℝ) * y) 0 := by fun_prop
    exact num.div den (by simp)
  have hl := (ht.log (by simpa [tiltedValue] using h)).const_mul x
  simpa [tiltedValue] using hl.continuousWithinAt (s := Set.Ioi (0:ℝ)) |>.tendsto

theorem spectral_average (ha : A.PosSemidef) (f : ℝ → ℝ) :
    (A * cfc f A).trace.re =
      ∑ i, ha.isHermitian.eigenvalues i * f (ha.isHermitian.eigenvalues i) := by
  let U : Matrix ι ι ℂ := ha.isHermitian.eigenvectorUnitary
  let a := ha.isHermitian.eigenvalues
  have uu : Uᴴ * U = 1 := ha.isHermitian.eigenvectorUnitary.property.1
  have e : A = U * diagonal (fun i => (a i : ℂ)) * Uᴴ := ha.isHermitian.spectral_theorem
  have d : cfc f A = U * diagonal (fun i => (f (a i) : ℂ)) * Uᴴ := ha.isHermitian.cfc_eq _
  change (A * cfc f A).trace.re = ∑ i, a i * f (a i)
  rw [d,e,Matrix.mul_assoc (U * _) Uᴴ,← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,
    uu,Matrix.one_mul,← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc,uu,Matrix.one_mul,diagonal_mul_diagonal,trace_diagonal]
  simp [Complex.re_sum]

theorem tilt_limit (ha : A.PosSemidef) :
    Tendsto (fun t => (A * cfc Real.log (cfc (tiltedValue ι t) A)).trace.re)
      (𝓝[>] 0) (𝓝 (A * cfc Real.log A).trace.re) := by
  have fs : (spectrum ℝ A).Finite := by
    rw [ha.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have eq (t : ℝ) : cfc Real.log (cfc (tiltedValue ι t) A) =
      cfc (Real.log ∘ tiltedValue ι t) A :=
    (cfc_comp _ _ _ ha.isHermitian ((fs.image _).continuousOn _) (fs.continuousOn _)).symm
  simp_rw [eq, spectral_average ha]
  exact tendsto_finsetSum _ fun i _ => tilted_log_limit ι

theorem faithful_tilt (ha : IsQuantumState A) {t : ℝ} (ht : 0 < t) :
    IsFaithfulState (cfc (tiltedValue ι t) A) := by
  let U : Matrix ι ι ℂ := ha.1.isHermitian.eigenvectorUnitary
  let a := ha.1.isHermitian.eigenvalues
  have uu : Uᴴ * U = 1 := ha.1.isHermitian.eigenvectorUnitary.property.1
  have hden : 0 < (1 : ℝ) + Fintype.card ι * t := by positivity
  have e : A = U * diagonal (fun i => (a i : ℂ)) * Uᴴ := ha.1.isHermitian.spectral_theorem
  have d : cfc (tiltedValue ι t) A =
      U * diagonal (fun i => (tiltedValue ι t (a i) : ℂ)) * Uᴴ := ha.1.isHermitian.cfc_eq _
  rw [d]
  constructor
  · have hp : (diagonal (fun i => (tiltedValue ι t (a i) : ℂ))).PosDef := by
      apply Matrix.PosDef.diagonal
      intro i
      exact Complex.pos_iff.mpr ⟨div_pos (add_pos_of_nonneg_of_pos
        (ha.1.eigenvalues_nonneg i) ht) hden,rfl⟩
    have hu : Function.Injective (Uᴴ.mulVec) := by
      intro x y h
      have h' := congrArg U.mulVec h
      have v : U * Uᴴ = 1 := ha.1.isHermitian.eigenvectorUnitary.property.2
      simpa only [Matrix.mulVec_mulVec,v,Matrix.one_mulVec] using h'
    simpa using hp.conjTranspose_mul_mul_same hu
  · have he := ha.2
    rw [e, trace_mul_cycle, uu, Matrix.one_mul, trace_diagonal] at he
    have h : ∑ i, a i = 1 := by
      apply Complex.ofReal_injective
      simpa using he
    rw [trace_mul_cycle, uu, Matrix.one_mul, trace_diagonal, ← Complex.ofReal_sum]
    simp only [tiltedValue, ← Finset.sum_div, Finset.sum_add_distrib, h, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, div_self hden.ne', Complex.ofReal_one]

theorem log_test_bound (ha : IsQuantumState A) {Δ : ℝ}
    (h : ∀ T, IsFaithfulState T → (A * (cfc Real.log T - cfc Real.log S)).trace.re ≤ Δ) :
    (A * (cfc Real.log A - cfc Real.log S)).trace.re ≤ Δ := by
  simp only [Matrix.mul_sub, trace_sub, Complex.sub_re] at h ⊢
  apply le_of_tendsto ((tilt_limit ha.1).sub_const (A * cfc Real.log S).trace.re)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h _ (faithful_tilt ha ht)

end LieMemory