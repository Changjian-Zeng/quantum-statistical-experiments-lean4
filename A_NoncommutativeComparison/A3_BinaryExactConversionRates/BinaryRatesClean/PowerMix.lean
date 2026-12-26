import PowerCancel
import CirclePower
import GateShift

noncomputable section
namespace CircleRead
open MeasureTheory SphereCalculus SphereMoments Filter Topology
set_option maxHeartbeats 1300000

theorem gate_mass {s : Set (Unit → ℂ)} (h : MeasurableSet s) :
    (∫ w, (gate s w).re ∂directions Unit) = (directions Unit).real s := by
  have eq (w : Unit → ℂ) : (gate s w).re = s.indicator (fun _ => (1 : ℝ)) w := by
    by_cases e : w ∈ s <;> simp [gate, e]
  simp_rw [eq]
  rw [integral_indicator_const _ h, smul_eq_mul, mul_one]

theorem gate_polynomial {s : Set (Unit → ℂ)} (h : MeasurableSet s) (ε : ℝ) (e : 0 < ε) :
    ∃ P : Polynomial ℂ, (∫ w, |(P.eval (w ())).re - (gate s w).re| ∂directions Unit) < ε := by
  let _ := directions_prob Unit
  obtain ⟨g, c, t⟩ := gate_cont h (ε/2) (half_pos e)
  obtain ⟨_, a, j, k, v⟩ := circle_density g c (ε/2) (half_pos e)
  obtain ⟨P, eq⟩ := circle_analytic a j k
  have gi : Integrable g (directions Unit) := shell_int fun _ _ => c.continuousAt
  have pi : Integrable (fun w : Unit → ℂ => (P.eval (w ())).re) (directions Unit) :=
    shell_int fun _ _ => (Complex.continuous_re.comp
      (P.continuous.comp (continuous_apply ()))).continuousAt
  have ci : Integrable (fun _ : Unit → ℂ => ε/2) (directions Unit) := integrable_const _
  have ji := (gi.sub' (gate_int h)).abs
  refine ⟨P, lt_of_le_of_lt (integral_mono_ae (pi.sub' (gate_int h)).abs (ci.add ji) ?_) ?_⟩
  · filter_upwards [directions_unit Unit] with w hw
    change |(P.eval (w ())).re - (gate s w).re| ≤ ε/2 + |g w - (gate s w).re|
    refine (abs_sub_le _ (g w) _).trans (add_le_add_left ?_ _)
    rw [eq w hw]
    simpa only [Complex.sub_re, Complex.ofReal_re] using
      (Complex.abs_re_le_norm _).trans (v w hw).le
  · change (∫ w, ε/2 + |g w - (gate s w).re| ∂directions Unit) < ε
    rw [integral_add ci ji, integral_const, probReal_univ, one_smul]
    linarith only [t]

theorem mix_difference {u v f : (Unit → ℂ) → ℝ}
    (a : Integrable u (directions Unit)) (b : Integrable v (directions Unit))
    (i : Integrable f (directions Unit)) {C : ℝ} (h : ∀ᵐ w ∂directions Unit, |f w| ≤ C) :
    |(∫ w, u w * f w ∂directions Unit) - ∫ w, v w * f w ∂directions Unit| ≤
      (∫ w, |u w - v w| ∂directions Unit) * C := by
  have p : ∀ᵐ w ∂directions Unit, ‖f w‖ ≤ C := by simpa only [Real.norm_eq_abs] using h
  have j := a.mul_bdd i.aestronglyMeasurable p
  have k := b.mul_bdd i.aestronglyMeasurable p
  rw [← integral_sub j k, ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (j.sub' k).abs ((a.sub' b).abs.mul_const C) ?_)
  filter_upwards [h] with w hw
  change |u w * f w - v w * f w| ≤ |u w - v w| * C
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)

theorem power_mix {s : Set (Unit → ℂ)} (h : MeasurableSet s) (f : (Unit → ℂ) → ℝ)
    (i : Integrable f (directions Unit)) {C : ℝ} (b : ∀ᵐ w ∂directions Unit, |f w| ≤ C) :
    Tendsto (fun n : ℕ => ∫ w : Unit → ℂ, (gate s w).re * f (w ^ n) ∂directions Unit)
      atTop (𝓝 ((directions Unit).real s * ∫ w, f w ∂directions Unit)) := by
  let _ := directions_prob Unit
  apply Metric.tendsto_nhds.mpr
  intro ε e
  let m := ∫ w, f w ∂directions Unit
  let M := max 1 (max C |m|)
  have mp : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨P, q⟩ := gate_polynomial h (ε/2/M) (div_pos (half_pos e) mp)
  let u (w : Unit → ℂ) := (P.eval (w ())).re
  have a : Integrable u (directions Unit) := shell_int fun _ _ =>
    (Complex.continuous_re.comp (P.continuous.comp (continuous_apply ()))).continuousAt
  have error (v : (Unit → ℂ) → ℝ) (j : Integrable v (directions Unit))
      (p : ∀ᵐ w ∂directions Unit, |v w| ≤ M) :
      |(∫ w, u w * v w ∂directions Unit) - ∫ w, (gate s w).re * v w ∂directions Unit| <
        ε / 2 :=
    (mix_difference a (gate_int h) j p).trans_lt ((lt_div_iff₀ mp).mp q)
  have avg := error (fun _ => m) (integrable_const _)
    (.of_forall fun _ => (le_max_right C _).trans (le_max_right _ _))
  rw [integral_mul_const, integral_mul_const, gate_mass h, show
    (∫ w, u w ∂directions Unit) = (P.eval 0).re from circle_center P] at avg
  filter_upwards [eventually_gt_atTop P.natDegree] with n hn
  have p := circle_power ((Nat.zero_le _).trans_lt hn)
  have j : Integrable (fun w : Unit → ℂ => f (w ^ n)) (directions Unit) :=
    p.integrable_comp_of_integrable i
  have v := error _ j (p.quasiMeasurePreserving.ae
    (b.mono fun _ hw => hw.trans ((le_max_left _ _).trans (le_max_right _ _))))
  have mean : (∫ w : Unit → ℂ, f (w ^ n) ∂directions Unit) = m := by
    have r : AEStronglyMeasurable f ((directions Unit).map (fun w => w ^ n)) := by
      rw [p.map_eq]
      exact i.aestronglyMeasurable
    rw [← integral_map p.measurable.aemeasurable r, p.map_eq]
  unfold u at v
  rw [power_poly P f n hn j, mean, abs_sub_comm] at v
  rw [Real.dist_eq]
  exact (abs_sub_le _ ((P.eval 0).re * m) _).trans_lt
    ((add_lt_add v avg).trans_eq (add_halves ε))

end CircleRead

#print axioms CircleRead.gate_mass
#print axioms CircleRead.gate_polynomial
#print axioms CircleRead.mix_difference
#print axioms CircleRead.power_mix
