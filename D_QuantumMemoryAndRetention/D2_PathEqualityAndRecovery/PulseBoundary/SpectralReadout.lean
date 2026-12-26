import ReadoutTrace
noncomputable section
namespace LieMemory
open Matrix Real
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

def traceEntropy (A B : Matrix ι ι ℂ) :=
  evaluation A (cfc Real.log A - cfc Real.log B)

theorem scaled_dot (c : ℝ) (z : ℂ) : dotRe (c * z) z = c * ‖z‖^2 := by
  rw [← dotRe_sq]
  simp [dotRe,mul_assoc]

theorem logarithm_value {U V : Matrix ι ι ℂ}
    (uu : Uᴴ * U = 1) (vv : Vᴴ * V = 1) (v : V * Vᴴ = 1)
    (a : ι → ℝ) {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    evaluation (basisMatrix U a)
      (basisMatrix U (fun i => log (a i)) - basisMatrix V (fun i => log (b i))) =
    ∑ ij, spectralWeights U V ij * (a ij.1 * log (a ij.1 / b ij.2)) := by
  have left (f : ι → ℝ) :
      changeBasis U V (basisMatrix U f) = diagonal (fun i => (f i : ℂ)) * (Uᴴ * V) := by
    rw [changeBasis,basisMatrix,← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,uu,Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have right (f : ι → ℝ) :
      changeBasis U V (basisMatrix V f) = (Uᴴ * V) * diagonal (fun i => (f i : ℂ)) := by
    rw [changeBasis,basisMatrix,Matrix.mul_assoc,Matrix.mul_assoc _ Vᴴ,vv,Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [evaluation,Matrix.mul_sub,trace_sub,Complex.sub_re]
  change evaluation (basisMatrix U a) _ - evaluation (basisMatrix U a) _ = _
  rw [rotated_first v a,rotated_first v a,left,right,Fintype.sum_prod_type,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [diagonal_mul,mul_diagonal,mul_comm ((Uᴴ*V) i j),scaled_dot,scaled_dot]
  by_cases e : a i = 0
  · simp [e]
  rw [log_div e (hb j).ne']
  unfold spectralWeights
  ring

theorem spectral_entropy {A B : Matrix ι ι ℂ} (ha : A.PosSemidef) (hb : B.PosDef) :
    let U : Matrix ι ι ℂ := ha.isHermitian.eigenvectorUnitary
    let V : Matrix ι ι ℂ := hb.isHermitian.eigenvectorUnitary
    let a := ha.isHermitian.eigenvalues
    let b := hb.isHermitian.eigenvalues
    traceEntropy A B = ∑ ij, spectralWeights U V ij * (a ij.1 * log (a ij.1 / b ij.2)) := by
  let U : Matrix ι ι ℂ := ha.isHermitian.eigenvectorUnitary
  let V : Matrix ι ι ℂ := hb.isHermitian.eigenvectorUnitary
  let a := ha.isHermitian.eigenvalues
  let b := hb.isHermitian.eigenvalues
  have uu : Uᴴ * U = 1 := ha.isHermitian.eigenvectorUnitary.property.1
  have vv : Vᴴ * V = 1 := hb.isHermitian.eigenvectorUnitary.property.1
  have v : V * Vᴴ = 1 := hb.isHermitian.eigenvectorUnitary.property.2
  have e : A = basisMatrix U a := ha.isHermitian.spectral_theorem
  have f : cfc Real.log A = basisMatrix U (fun i => log (a i)) := ha.isHermitian.cfc_eq _
  have g : cfc Real.log B = basisMatrix V (fun i => log (b i)) := hb.isHermitian.cfc_eq _
  unfold traceEntropy
  rw [f,g]
  exact (congrArg (fun X => evaluation X _) e).trans
    (logarithm_value uu vv v a (b := b) hb.eigenvalues_pos)

theorem measurement_entropy {A B : Matrix ι ι ℂ} (ha : A.PosSemidef) (hb : B.PosDef)
    {N : α → Matrix ι ι ℂ} (hn : ∀ i, 0 ≤ N i) (h1 : ∑ i, N i = 1)
    (dom : ∀ i, 0 < evaluation A (N i) → 0 < evaluation B (N i)) :
    discrepancy (fun i => evaluation A (N i)) (fun i => evaluation B (N i)) ≤
      traceEntropy A B := by
  let U : Matrix ι ι ℂ := ha.isHermitian.eigenvectorUnitary
  let V : Matrix ι ι ℂ := hb.isHermitian.eigenvectorUnitary
  let a := ha.isHermitian.eigenvalues
  let b := hb.isHermitian.eigenvalues
  have u : U * Uᴴ = 1 := ha.isHermitian.eigenvectorUnitary.property.2
  have v : V * Vᴴ = 1 := hb.isHermitian.eigenvectorUnitary.property.2
  have e : A = basisMatrix U a := ha.isHermitian.spectral_theorem
  have f : B = basisMatrix V b := hb.isHermitian.spectral_theorem
  rw [spectral_entropy ha hb]
  refine compare_measured (w := spectralWeights U V) (a := fun ij => a ij.1)
    (b := fun ij => b ij.2) (fun i =>
      positive_pair (Matrix.nonneg_iff_posSemidef.mpr ha) (hn i)) dom
    (fun i => ha.eigenvalues_nonneg i.1) (fun i => hb.eigenvalues_pos i.2) ?_ ?_
  · simp only [evaluation,← Complex.re_sum,← trace_sum,← Matrix.mul_sum,h1,Matrix.mul_one]
    exact (congrArg (fun X : Matrix ι ι ℂ => X.trace.re) e).trans (spectral_mass v a)
  intro t ht
  obtain ⟨X,hx,bound⟩ := estimate_lower (Matrix.nonneg_iff_posSemidef.mpr ha)
    (Matrix.nonneg_iff_posSemidef.mpr hb.posSemidef) hn h1 ht
  refine bound.trans ?_
  rw [e,f]
  exact spectral_upper u v ha.eigenvalues_nonneg hb.eigenvalues_pos ht hx

end LieMemory
