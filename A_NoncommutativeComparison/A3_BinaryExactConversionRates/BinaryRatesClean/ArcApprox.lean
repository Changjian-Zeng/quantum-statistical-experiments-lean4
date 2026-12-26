import ArcPieces
import Mathlib.MeasureTheory.Measure.MeasuredSets

noncomputable section
namespace CircleRead
open MeasureTheory SphereMoments SphereCalculus Set MeasurableSpace
open scoped symmDiff ENNReal

def arcAngle (w : Unit → ℂ) : ℝ := Complex.arg (w ())

theorem angle_meas : Measurable arcAngle :=
  Complex.measurable_arg.comp (measurable_pi_apply ())

def arcRing : Set (Set ℝ) := {t | MeasurableSet t ∧ Pieces (arcAngle ⁻¹' t)}

theorem arc_ring : IsSetRing arcRing where
  empty_mem := ⟨MeasurableSet.empty, pieces_empty⟩
  union_mem := fun _ _ hs ht => ⟨hs.1.union ht.1, hs.2.union ht.2⟩
  sdiff_mem := fun _ _ hs ht => ⟨hs.1.diff ht.1, hs.2.diff ht.2⟩

theorem arc_generate : (inferInstance : MeasurableSpace ℝ) = generateFrom arcRing := by
  apply le_antisymm
  · rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iic]
    apply generateFrom_mono
    rintro _ ⟨t, rfl⟩
    exact ⟨measurableSet_Iic, pieces_cut t⟩
  · exact generateFrom_le fun _ ht => ht.1

theorem arc_approx {s : Set (Unit → ℂ)} (h : MeasurableSet s) (ε : ℝ) (e : 0 < ε) :
    ∃ t, MeasurableSet t ∧ Pieces t ∧ (directions Unit).real (s ∆ t) < ε := by
  let _ := directions_prob Unit
  let ν := (directions Unit).map arcAngle
  have cover : ∃ D : Set (Set ℝ), D.Countable ∧ D ⊆ arcRing ∧ ν (⋃₀ D)ᶜ = 0 := by
    refine ⟨{univ}, countable_singleton _, ?_, by simp⟩
    rw [singleton_subset_iff]
    exact ⟨MeasurableSet.univ, pieces_univ⟩
  let q : ℝ → Unit → ℂ := fun t _ => Complex.exp ((t : ℂ) * Complex.I)
  have mq : Measurable q := (show Continuous q by unfold q; fun_prop).measurable
  have hs : MeasurableSet (q ⁻¹' s) := mq h
  obtain ⟨t, ht, d⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    arc_ring cover arc_generate hs (ENNReal.ofReal_pos.mpr e)
  refine ⟨arcAngle ⁻¹' t, angle_meas ht.1, ht.2, ?_⟩
  have eq : (s ∆ (arcAngle ⁻¹' t)) =ᵐ[directions Unit] (arcAngle ⁻¹' (t ∆ (q ⁻¹' s))) := by
    rw [symmDiff_comm s]
    filter_upwards [directions_unit Unit] with w u
    have inv : q (arcAngle w) = w := by
      funext i
      cases i
      have v := Complex.norm_mul_exp_arg_mul_I (w ())
      rw [shift_unit_norm u, Complex.ofReal_one, one_mul] at v
      exact v
    simp only [mem_symmDiff, mem_preimage, inv]
  apply ENNReal.toReal_lt_of_lt_ofReal
  rw [measure_congr eq, ← Measure.map_apply angle_meas (ht.1.symmDiff hs)]
  exact d

end CircleRead
#print axioms CircleRead.arcAngle
#print axioms CircleRead.angle_meas
#print axioms CircleRead.arcRing
#print axioms CircleRead.arc_ring
#print axioms CircleRead.arc_generate
#print axioms CircleRead.arc_approx
