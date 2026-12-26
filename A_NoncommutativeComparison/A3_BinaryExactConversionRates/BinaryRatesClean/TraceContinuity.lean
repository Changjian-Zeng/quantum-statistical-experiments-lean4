import ReadContinuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

noncomputable section
namespace CircleRead
open Matrix Filter Topology JointGrid QCert RegularBridge ExteriorPowers
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {D : Type} [Fintype D] [DecidableEq D]

theorem trace_calculus {B : Sq D} (b : B.PosDef) (q : ℝ) :
    (massPower B q).trace.re = (cfc (fun x : ℝ => x ^ q) B).trace.re := by
  obtain ⟨P, p, t, e⟩ := eigen_projection b.1
  have a := mass_power p b.eigenvalues_pos q
  rw [e] at a
  rw [a, eval_unit_trace t, b.1.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem trace_limit {A : ℕ → Sq D} {B : Sq D} (p : ∀ n, (A n).PosDef)
    (b : B.PosDef) (h : Tendsto A atTop (𝓝 B)) (q : ℝ) (r : 0 < q) :
    Tendsto (fun n => (massPower (A n) q).trace.re) atTop (𝓝 (massPower B q).trace.re) := by
  let f := fun x : ℝ => x ^ q
  have cf : Continuous f := continuous_id.rpow_const fun _ => Or.inr r.le
  have cc : ContinuousOn (fun M : Sq D => cfc f M) {M | M.PosDef} := by
    exact (continuous_id.continuousOn).cfc_of_mem_nhdsSet f
      (s := Set.univ) Filter.univ_mem (fun _ hM => hM.1.isSelfAdjoint) cf.continuousOn
  have hc : Tendsto (fun n => cfc f (A n)) atTop (𝓝 (cfc f B)) :=
    (cc.continuousWithinAt b).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall p⟩)
  have ct : Continuous (fun M : Sq D => M.trace.re) := by
    simp only [Matrix.trace]
    fun_prop
  rw [trace_calculus b]
  exact ((ct.tendsto _).comp hc).congr (fun n => (trace_calculus (p n) q).symm)

end CircleRead
#print axioms CircleRead.trace_calculus
#print axioms CircleRead.trace_limit
