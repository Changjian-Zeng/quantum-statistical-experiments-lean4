import GateShift
import MinEnergy

noncomputable section
namespace CircleRead
open Matrix SphereMoments SphereCalculus MeasureTheory JointGrid Metric
open scoped Classical

variable {L D : Type}

theorem gate_control [Fintype L] (F : ℂ × ℂ → L → ℝ) (c : Continuous F)
    (ε : ℝ) (p : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ z a b : ℂ, ‖z‖ ≤ 1 → ‖a‖ ≤ 2 → ‖b‖ ≤ 2 →
      ∀ i, F (z,a) i ≤ F (z,b) i + (ε + K * ‖a - b‖ ^ 2) := by
  let S := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 2
  have h : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨B, m⟩ := h.exists_bound_of_continuousOn c.continuousOn
  obtain ⟨δ, d, u⟩ := Metric.uniformContinuousOn_iff.mp
    (h.uniformContinuousOn_of_continuous c.continuousOn) ε p
  let K := 2 * (|B| + 1) / δ ^ 2
  have k : 0 < K := by unfold K; positivity
  refine ⟨K, k, fun z a b nz na nb i => ?_⟩
  have x : (z,a) ∈ S := ⟨by simpa [mem_closedBall] using nz, by simpa [mem_closedBall] using na⟩
  have y : (z,b) ∈ S := ⟨x.1, by simpa [mem_closedBall] using nb⟩
  apply sub_le_iff_le_add'.mp
  rcases lt_or_ge ‖a - b‖ δ with e | e
  · have t := u (z,a) x (z,b) y (by rw [Prod.dist_eq, dist_self, dist_eq_norm]; exact max_lt d e)
    rw [dist_eq_norm] at t
    have r : |F (z,a) i - F (z,b) i| ≤ ‖F (z,a) - F (z,b)‖ :=
      norm_le_pi_norm (F (z,a) - F (z,b)) i
    exact ((le_abs_self _).trans (r.trans t.le)).trans
      (le_add_of_nonneg_right (mul_nonneg k.le (sq_nonneg _)))
  have r : |F (z,a) i| ≤ B := (norm_le_pi_norm _ i).trans (m _ x)
  have s : |F (z,b) i| ≤ B := (norm_le_pi_norm _ i).trans (m _ y)
  have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.le e 2) k.le
  have q : K * δ ^ 2 = 2 * (|B| + 1) := div_mul_cancel₀ _ (pow_ne_zero 2 d.ne')
  linarith only [(le_abs_self _).trans r, (neg_le_abs _).trans s, t, q, p, le_abs_self B]

theorem gate_factor (P Q : D → Polynomial ℂ) (e : vecAt P 0 = vecAt Q 0) :
    ∃ R : D → Polynomial ℂ, ∀ z, vecAt P z = vecAt Q z + z • vecAt R z := by
  obtain ⟨R, h⟩ := shifted_vec (P-Q)
  refine ⟨R, fun z => ?_⟩
  have t := h z
  rw [vec_sub, vec_sub, e, sub_self, zero_add] at t
  exact sub_eq_iff_eq_add'.mp t

theorem gate_poly (Q R : D → Polynomial ℂ) (n : ℕ) (hn : 0 < n) (S : Polynomial ℂ)
    (u : S.eval 0 = 0) :
    ∃ T : D → Polynomial ℂ, vecAt T 0 = vecAt Q 0 ∧
      ∀ z, vecAt T z = vecAt Q (z ^ n) + S.eval z • vecAt R (z ^ n) := by
  let T := fun i => (Q i).comp (Polynomial.X ^ n) + S * (R i).comp (Polynomial.X ^ n)
  have a (z : ℂ) : vecAt T z = vecAt Q (z ^ n) + S.eval z • vecAt R (z ^ n) := by
    funext i
    simp only [vecAt, T, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨T, by rw [a, u, zero_pow hn.ne', zero_smul, add_zero], a⟩

theorem gate_piecewise {s : Set (Unit → ℂ)} (h : MeasurableSet s)
    {f g : (Unit → ℂ) → ℝ} (i : Integrable f (directions Unit))
    (j : Integrable g (directions Unit)) :
    Integrable (fun w => if w ∈ s then f w else g w) (directions Unit) := by
  refine ((i.indicator h).add (j.indicator h.compl)).congr
    (Filter.Eventually.of_forall fun w => ?_)
  by_cases a : w ∈ s <;> simp [a]

end CircleRead

#print axioms CircleRead.gate_control
#print axioms CircleRead.gate_factor
#print axioms CircleRead.gate_poly
#print axioms CircleRead.gate_piecewise
