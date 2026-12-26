import KernelTests

noncomputable section
namespace SphereCalculus
open Matrix CircleLimits SphereMoments MeasureTheory Filter Topology
set_option maxHeartbeats 1200000

variable {D : Type} [Fintype D] {g : (D → ℂ) → ℝ}

def realField (g : (D → ℂ) → ℝ) (b : Continuous g) : FieldSpace D :=
  ⟨fun z => (g z : ℂ), Complex.continuous_ofReal.comp b⟩

theorem real_phase_error (b : Continuous g) (x z : D → ℂ) :
    phaseError 0 (realField g b) x z = |g z - g x| := by
  change ‖(star z ⬝ᵥ x)^0 * (g z : ℂ) - (g x : ℂ)‖ = _
  rw [pow_zero, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

theorem invariant_error (b : Continuous g) (a : Invariant g) (ε : ℝ) (e : 0 < ε) :
    ∃ r K : ℝ, 0 < r ∧ r < 1 ∧ ∀ n : ℕ, ∀ x, star x ⬝ᵥ x = 1 →
      ∀ z, star z ⬝ᵥ z = 1 →
        axisCoord x z ^ n * |g z - g x| ≤ axisCoord x z ^ n * ε + r ^ n * K := by
  have q : PhaseOrder 0 (realField g b) := by
    intro x u c h
    change (g (c • x) : ℂ) = c ^ 0 * (g x : ℂ)
    rw [a x u c h, pow_zero, one_mul]
  obtain ⟨r, K, p, h, k, d⟩ := phase_error q ε e
  refine ⟨r, K, p, h, ?_⟩
  intro n x u z v
  rw [← real_phase_error b]
  have j := (axis_mem u v).1
  obtain ⟨l, t⟩ := d x u z v
  rcases le_or_gt (axisCoord x z) r with s | s
  · exact le_add_of_nonneg_of_le (mul_nonneg (pow_nonneg j n) e.le)
      ((mul_le_mul_of_nonneg_left l (pow_nonneg j n)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ j s n) k))
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (t s) (pow_nonneg j n))
      (mul_nonneg (pow_nonneg p.le n) k)

variable [DecidableEq D]

theorem real_average (b : Continuous g) (n : ℕ) (x : D → ℂ) :
    avgWord 0 n (realField g b) x = (levelMean g n x : ℂ) := by
  change (sizeAt D n : ℂ) * (∫ z, ((axisCoord x z ^ n : ℝ) : ℂ) *
    ((star z ⬝ᵥ x)^0 * (g z : ℂ)) ∂directions D) = _
  simp only [pow_zero, one_mul, ← Complex.ofReal_mul, integral_complex_ofReal, levelMean]

variable [Nonempty D]

theorem scaled_tail (D : Type) [Fintype D] [DecidableEq D] [Nonempty D]
    {r : ℝ} (p : 0 < r) (h : r < 1) :
    Tendsto (fun n : ℕ => scaleAt D n * r ^ n) atTop (𝓝 0) := by
  let q := Real.sqrt r
  have hp : 0 < q := Real.sqrt_pos.mpr p
  have sq : q * q = r := Real.mul_self_sqrt p.le
  have hq : q < 1 := by nlinarith [sq]
  have l : Tendsto (fun n : ℕ => (n : ℝ) * q ^ n) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 hp.le hq
  have k := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hq).const_mul (Fintype.card D : ℝ)
  have lim := (l.add k).mul (average_tail D hp hq)
  rw [mul_zero] at lim
  refine lim.congr' (Eventually.of_forall ?_)
  intro n
  change ((n : ℝ) * q ^ n + (Fintype.card D : ℝ) * q ^ n) * (sizeAt D n * q ^ n) =
    scaleAt D n * r ^ n
  rw [scaleAt, size_step, ← add_mul, mul_mul_mul_comm, ← mul_pow, sq]

theorem axis_error (b : Continuous g) (a : Invariant g) (ε : ℝ) (e : 0 < ε) :
    ∃ R : ℕ → ℝ, Tendsto (fun n => scaleAt D n * R n) atTop (𝓝 0) ∧
      ∀ n x, star x ⬝ᵥ x = 1 → ∀ z, star z ⬝ᵥ z = 1 →
        axisCoord x z ^ n * |g z - g x| ≤ axisCoord x z ^ n * ε + R n := by
  obtain ⟨r, K, hp, hr, d⟩ := invariant_error b a ε e
  refine ⟨fun n => r ^ n * K, ?_, d⟩
  simpa only [mul_assoc, zero_mul] using (scaled_tail D hp hr).mul_const K

theorem uniform_axis (b : Continuous g) (a : Invariant g) (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x, star x ⬝ᵥ x = 1 → |levelMean g (n+1) x - g x| ≤ ε := by
  obtain ⟨r, K, hp, hr, d⟩ := invariant_error b a (ε / 2) (half_pos e)
  have t : Tendsto (fun n : ℕ => sizeAt D (n+1) * (r ^ (n+1) * K)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_assoc, zero_mul] using
      ((average_tail D hp hr).comp (tendsto_add_atTop_nat 1)).mul_const K
  filter_upwards [t.eventually (gt_mem_nhds (half_pos e))] with n hn
  intro x u
  have l := average_error u (Nat.succ_pos n) 0 (realField g b) (ε := ε / 2)
    (R := r ^ (n+1) * K) (fun z v => by rw [real_phase_error]; exact d (n+1) x u z v)
  rw [real_average] at l
  change ‖(levelMean g (n+1) x : ℂ) - (g x : ℂ)‖ ≤ _ at l
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at l
  exact l.trans ((add_le_add_right (le_of_lt hn) _).trans_eq (add_halves ε))

end SphereCalculus

#print axioms SphereCalculus.realField
#print axioms SphereCalculus.real_phase_error
#print axioms SphereCalculus.invariant_error
#print axioms SphereCalculus.real_average
#print axioms SphereCalculus.scaled_tail
#print axioms SphereCalculus.axis_error
#print axioms SphereCalculus.uniform_axis
