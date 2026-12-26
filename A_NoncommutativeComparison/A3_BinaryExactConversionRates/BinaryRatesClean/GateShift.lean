import ShiftUniform
import Mathlib.MeasureTheory.Function.ContinuousMapDense

noncomputable section
namespace CircleRead
open Matrix SphereMoments SphereCalculus Filter MeasureTheory

def gate (s : Set (Unit → ℂ)) (w : Unit → ℂ) : ℂ := s.indicator (fun _ => (1 : ℂ)) w

variable {s : Set (Unit → ℂ)}

theorem gate_real (s : Set (Unit → ℂ)) (w : Unit → ℂ) :
    ((gate s w).re : ℂ) = gate s w ∧ (gate s w).re ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : w ∈ s <;> simp [gate, h]

theorem gate_int (h : MeasurableSet s) :
    Integrable (fun w => (gate s w).re) (directions Unit) := by
  let _ := directions_prob Unit
  exact ((integrable_const (μ := directions Unit) (1 : ℂ)).indicator h).re

theorem gate_cont (h : MeasurableSet s) (ε : ℝ) (e : 0 < ε) :
    ∃ g : (Unit → ℂ) → ℝ, Continuous g ∧
      (∫ w, |g w - (gate s w).re| ∂directions Unit) < ε := by
  let _ := directions_prob Unit
  obtain ⟨g, b, _⟩ := (gate_int h).exists_boundedContinuous_integral_sub_le (half_pos e)
  refine ⟨g, g.continuous, ?_⟩
  simp_rw [Real.norm_eq_abs, abs_sub_comm _ (g _)] at b
  exact b.trans_lt (half_lt_self e)

theorem gate_box (h : MeasurableSet s) (ε : ℝ) (e : 0 < ε) :
    ∃ g : (Unit → ℂ) → ℝ, Continuous g ∧ (∀ w, g w ∈ Set.Icc (0 : ℝ) 1) ∧
      (∫ w, |g w - (gate s w).re| ∂directions Unit) < ε := by
  obtain ⟨f, c, a⟩ := gate_cont h ε e
  let g := fun w => min 1 (max 0 (f w))
  have cg : Continuous g := continuous_const.min (continuous_const.max c)
  have b (w) : g w ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have i : Integrable f (directions Unit) := shell_int fun _ _ => c.continuousAt
  have j : Integrable g (directions Unit) := shell_int fun _ _ => cg.continuousAt
  refine ⟨g, cg, b, lt_of_le_of_lt (integral_mono (j.sub' (gate_int h)).abs
    (i.sub' (gate_int h)).abs ?_) a⟩
  intro w
  obtain ⟨_, lo, hi⟩ := gate_real s w
  change |min 1 (max 0 (f w)) - (gate s w).re| ≤ |f w - (gate s w).re|
  rcases le_total (f w) 0 with t | t
  · rw [max_eq_left t, min_eq_right zero_le_one, abs_of_nonpos (sub_nonpos.mpr lo),
      abs_of_nonpos (sub_nonpos.mpr (t.trans lo))]
    linarith
  rw [max_eq_right t]
  rcases le_total (f w) 1 with u | u
  · rw [min_eq_right u]
  rw [min_eq_left u, abs_of_nonneg (sub_nonneg.mpr hi),
    abs_of_nonneg (sub_nonneg.mpr (hi.trans u))]
  linarith

theorem gate_error {g : ℝ} (b : g ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (d : δ ≤ 1)
    {w : Unit → ℂ} (u : star w ⬝ᵥ w = 1) {z : ℂ} {n : ℕ}
    (t : ‖z - (g : ℂ) * w () ^ n‖ < δ) :
    ‖z‖ ≤ 2 ∧ ‖z - gate s w * w () ^ n‖ ^ 2 ≤ 2 * (δ + |g - (gate s w).re|) := by
  have nw : ‖w () ^ n‖ = 1 := by rw [norm_pow, shift_unit_norm u, one_pow]
  have v : ‖(g : ℂ) * w () ^ n‖ ≤ 1 := by
    rw [norm_mul, nw, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg b.1]
    exact b.2
  have a := gate_real s w
  have r : ‖(g : ℂ) * w () ^ n - gate s w * w () ^ n‖ = |g - (gate s w).re| := by
    rw [← sub_mul, norm_mul, nw, mul_one, ← Real.norm_eq_abs, ← Complex.norm_real,
      Complex.ofReal_sub, a.1]
  have l : |g - (gate s w).re| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [b.1,a.2.2], by linarith [b.2,a.2.1]⟩
  have q := norm_sub_le_norm_sub_add_norm_sub z ((g : ℂ) * w () ^ n) (gate s w * w () ^ n)
  rw [r] at q
  constructor
  · linarith only [norm_le_norm_sub_add z ((g : ℂ) * w () ^ n), t, v, d]
  have h := q.trans (add_le_add_left t.le _)
  have m : δ + |g - (gate s w).re| ≤ 2 := by linarith only [l,d]
  rw [sq]
  exact mul_le_mul (h.trans m) h (norm_nonneg _) (by norm_num)

theorem gate_shift (h : MeasurableSet s) (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ R : Polynomial ℂ, R.eval 0 = 0 ∧
      (∫ w : Unit → ℂ, ‖R.eval (w ()) - gate s w * w () ^ n‖ ^ 2 ∂directions Unit) < ε ∧
      (∀ᵐ w ∂directions Unit, ‖R.eval (w ())‖ ≤ 2) := by
  let _ := directions_prob Unit
  let δ := min 1 (ε / 6)
  have d : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨g, c, b, a⟩ := gate_box h δ d
  obtain ⟨m, t⟩ := shift_density g c δ d
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨R, r, v⟩ := t n hn
  have i : Integrable g (directions Unit) := shell_int fun _ _ => c.continuousAt
  have j := (i.sub' (gate_int h)).abs
  have k : Integrable (fun _ : Unit → ℂ => δ) (directions Unit) := integrable_const _
  let E := fun w : Unit → ℂ => ‖R.eval (w ()) - gate s w * w () ^ n‖ ^ 2
  let F := fun w : Unit → ℂ => 2 * (δ + |g w - (gate s w).re|)
  have fi : Integrable F (directions Unit) := (k.add j).const_mul 2
  have l : ∀ᵐ w ∂directions Unit, ‖R.eval (w ())‖ ≤ 2 ∧ E w ≤ F w :=
    (directions_unit Unit).mono fun w u => gate_error (s := s) (b w)
      (min_le_left _ _) u (v w u)
  have em : Measurable E := by
    have mg : Measurable (gate s) := measurable_const.indicator h
    unfold E
    exact (((R.continuous.comp (continuous_apply ())).measurable.sub
      (mg.mul ((measurable_pi_apply ()).pow_const n))).norm).pow_const 2
  have ei : Integrable E (directions Unit) := by
    refine fi.mono' em.aestronglyMeasurable ?_
    filter_upwards [l] with w hw
    rw [Real.norm_of_nonneg (show 0 ≤ E w from sq_nonneg _)]
    exact hw.2
  refine ⟨R, r, lt_of_le_of_lt (integral_mono_ae ei fi (l.mono fun _ hw => hw.2)) ?_,
    l.mono fun _ hw => hw.1⟩
  unfold F
  rw [integral_const_mul, integral_add k j, integral_const, probReal_univ, one_smul]
  linarith only [a, show δ ≤ ε / 6 from min_le_right _ _, e]

end CircleRead

#print axioms CircleRead.gate
#print axioms CircleRead.gate_real
#print axioms CircleRead.gate_int
#print axioms CircleRead.gate_cont
#print axioms CircleRead.gate_box
#print axioms CircleRead.gate_error
#print axioms CircleRead.gate_shift
