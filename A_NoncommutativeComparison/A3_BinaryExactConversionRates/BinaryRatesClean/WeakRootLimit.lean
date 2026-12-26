import WeakRoot
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert CongruentForms Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000
variable {G : Type} [Fintype G] [DecidableEq G] {ρ Q : Sq G}

theorem axis_choices (hr : IsQuantumState ρ) (hq : Q.IsHermitian) (qq : Q*Q = Q)
    (h : (fill Q ρ).PosDef) :
    ∃ Y : Sq G → Sq G, ContinuousAt Y ρ ∧ AxisInverse Q ρ (Y ρ) ∧
      ∀ᶠ B in 𝓝 ρ, IsQuantumState B → AxisInverse Q B (Y B) := by
  classical
  let f : Sq G → Sq G := fun B => if IsQuantumState B then B else ρ
  have e : f ρ = ρ := ite_eq_left hr
  have t : Tendsto f (𝓝 ρ) (𝓝 ρ) := by
    refine tendsto_def.mpr fun U hU => ?_
    filter_upwards [hU] with B hB
    change f B ∈ U
    by_cases p : IsQuantumState B
    · rwa [show f B = B from ite_eq_left p]
    · rw [show f B = ρ from ite_eq_right p]
      exact mem_of_mem_nhds hU
  have v : Continuous (fill Q) :=
    ((continuous_const.mul continuous_id).mul continuous_const).add continuous_const
  have c : Tendsto (fun B => fill Q (f B)) (𝓝 ρ) (𝓝 (fill Q ρ)) := (v.tendsto ρ).comp t
  have b : ∀ᶠ B in 𝓝 ρ, (fill Q (f B)).PosDef := by
    filter_upwards [c.eventually (near_definite h)] with B hB
    have hb : IsQuantumState (f B) := by unfold f; split <;> assumption
    apply hB
    have hqB := (hb.1.mul_mul_conjTranspose_same Q).1
    rw [hq.eq] at hqB
    exact hqB.add (Matrix.isHermitian_one.sub hq)
  have sq : Tendsto (fun B => CFC.sqrt (fill Q (f B))) (𝓝 ρ) (𝓝 (CFC.sqrt (fill Q ρ))) :=
    (CFC.continuousOn_sqrt.continuousWithinAt h.posSemidef.nonneg).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨c,b.mono fun _ hb => hb.posSemidef.nonneg⟩)
  have inv : ContinuousAt (Ring.inverse : ℂ → ℂ) (CFC.sqrt (fill Q ρ)).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp (form_sqrt_pos h).isUnit).ne_zero
  refine ⟨fun B => axisRoot Q (f B),?_,?_,?_⟩
  · change Tendsto (fun B => axisRoot Q (f B)) (𝓝 ρ) (𝓝 (axisRoot Q (f ρ)))
    rw [e]
    exact ((continuousAt_matrix_inv _ inv).tendsto.comp sq).sub_const (1-Q)
  · change AxisInverse Q ρ (axisRoot Q (f ρ))
    rw [e]
    exact axis_inverse hq qq h
  · filter_upwards [b] with B hb hp
    rw [show f B = B from ite_eq_left hp] at hb ⊢
    exact axis_inverse hq qq hb

end ArcRates
#print axioms ArcRates.axis_choices
