import PeakConclusion
import TraceConclusion

noncomputable section
namespace ExteriorPowers
open PeakForms JointGrid SingleSign RegularBridge WindowBridge Matrix QuantumCommon QCert
open scoped MatrixOrder ComplexOrder

theorem eigen_projection {I : Type} [Fintype I] [DecidableEq I] {H : Sq I}
    (h : H.IsHermitian) :
    ∃ P : I → Sq I, ProjectionFamily P ∧ (∀ i, (P i).trace.re = 1) ∧
      binEval P h.eigenvalues = H := by
  let U : Sq I := h.eigenvectorUnitary
  have l : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have r : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have e : H = U * diagonal (fun i => (h.eigenvalues i : ℂ)) * Uᴴ := h.spectral_theorem
  refine ⟨fun i => U * Matrix.single i i (1 : ℂ) * Uᴴ, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul,
      conjTranspose_single, star_one, Matrix.mul_assoc]
  · intro i
    rw [atAngle_rotate U l, single_mul_single_same, one_mul]
  · intro i j ne
    rw [atAngle_rotate U l, single_mul_single_of_ne _ _ _ _ ne,
      Matrix.mul_zero, Matrix.zero_mul]
  · rw [← Matrix.sum_mul, ← Matrix.mul_sum, Matrix.sum_single_one, Matrix.mul_one, r]
  · intro i
    rw [Matrix.trace_mul_cycle, l, Matrix.one_mul, trace_single_eq_same, Complex.one_re]
  · refine Eq.trans ?_ e.symm
    rw [← Matrix.sum_single_eq_diagonal, Matrix.mul_sum, Matrix.sum_mul, binEval]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Complex.coe_smul, Matrix.smul_single,
      smul_eq_mul, mul_one]

variable {L : Type} {M : ∀ X : Packet L, Sq X.D}

theorem eigen_positive (X : Packet L) (h : (M X).PosDef) :
    ∀ i, 0 < h.1.eigenvalues i := h.eigenvalues_pos

theorem trace_eigen (X : Packet L) (h : (M X).PosDef) (q : ℝ) :
    traceValue M q X = ∑ i, (h.1.eigenvalues i) ^ q := by
  obtain ⟨P, p, t, e⟩ := eigen_projection h.1
  exact traceValue_eval p t (fun i => (h.eigenvalues_pos i).le) e q

theorem top_eigen (X : Packet L) (h : (M X).PosDef) [Nonempty X.D] (q : ℝ) :
    topValue M q X = (peak h.1.eigenvalues) ^ q := by
  obtain ⟨P, p, t, e⟩ := eigen_projection h.1
  exact topValue_eval p t (fun i => (h.eigenvalues_pos i).le) e q

end ExteriorPowers

#print axioms ExteriorPowers.eigen_projection
#print axioms ExteriorPowers.eigen_positive
#print axioms ExteriorPowers.trace_eigen
#print axioms ExteriorPowers.top_eigen
