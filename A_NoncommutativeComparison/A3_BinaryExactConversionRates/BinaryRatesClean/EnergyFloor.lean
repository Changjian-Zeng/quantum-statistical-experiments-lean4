import ReadCriterion

noncomputable section
namespace CircleRead
open Matrix QCert JointGrid CircleLimits SphereMoments SphereCalculus MeasureTheory
open scoped MatrixOrder ComplexOrder

variable {L : Type} [Fintype L]

theorem center_estimate {D : Type} [Fintype D] (P : D → Polynomial ℂ)
    (x : D → ℂ) (h : vecAt P 0 = x) :
    ∃ Q : Polynomial ℂ, (Q.eval 0).re = (star x ⬝ᵥ x).re ∧
      ∀ z : ℂ, (Q.eval z).re ≤ (star (vecAt P z) ⬝ᵥ vecAt P z).re := by
  let T := ∑ i, Polynomial.C (star (x i)) * P i
  have t (z : ℂ) : T.eval z = star x ⬝ᵥ vecAt P z := by
    simp only [T, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      dotProduct, Pi.star_apply, vecAt]
  refine ⟨T + T - Polynomial.C (star x ⬝ᵥ x), ?_, ?_⟩
  · rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C, t, h, add_sub_cancel_right]
  intro z
  rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C, t,
    Complex.sub_re, Complex.add_re]
  let v := vecAt P z
  have e : 0 ≤ (star (v-x) ⬝ᵥ (v-x)).re :=
    (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (v-x))).1
  have q : (star v ⬝ᵥ x).re = (star x ⬝ᵥ v).re := by
    rw [star_dotProduct v x, Complex.star_def, Complex.conj_re]
  rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, Complex.sub_re,
    Complex.sub_re, Complex.sub_re, q] at e
  change (star x ⬝ᵥ v).re + (star x ⬝ᵥ v).re - (star x ⬝ᵥ x).re ≤ (star v ⬝ᵥ v).re
  linarith only [e]

theorem energy_nonneg (W : Packet L) (k : (Unit → ℂ) → L)
    (m : ∀ l, MeasurableSet {w | k w = l}) (P : W.D → Polynomial ℂ) :
    0 ≤ labelEnergy W 0 k P := by
  let _ := directions_prob Unit
  have i : Integrable (fun _ : Unit → ℂ => (0 : ℝ)) (directions Unit) := integrable_const _
  refine (integral_zero _ _).symm.trans_le (integral_mono i (label_int W 0 k m P) ?_)
  intro w
  simp only [labelForm, Pi.zero_apply, Real.exp_zero, one_mul]
  exact (Complex.nonneg_iff.mp
    ((W.hp (k w)).inv.posSemidef.dotProduct_mulVec_nonneg (vecAt P (w ())))).1

theorem energy_floor (W : Packet L) (k : (Unit → ℂ) → L)
    (m : ∀ l, MeasurableSet {w | k w = l}) (x : W.D → ℂ) (n : x ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ P : W.D → Polynomial ℂ, vecAt P 0 = x →
      b ≤ labelEnergy W 0 k P := by
  have : Nonempty W.D := by
    by_contra! h
    exact n (Subsingleton.elim _ _)
  obtain ⟨l, _, p, _, a⟩ := direction_interval (fun i => (W.hp i).inv)
  have px := (Complex.pos_iff.mp (Matrix.dotProduct_star_self_pos_iff.mpr n)).1
  refine ⟨l * (star x ⬝ᵥ x).re, mul_pos p px, fun P h => ?_⟩
  obtain ⟨Q, q, b⟩ := center_estimate P x h
  have i : Integrable (fun w : Unit → ℂ => (Q.eval (w ())).re) (directions Unit) :=
    shell_int fun _ _ => (Complex.continuous_re.comp
      (Q.continuous.comp (continuous_apply ()))).continuousAt
  rw [← q, ← circle_center, ← integral_const_mul]
  refine integral_mono (i.const_mul l) (label_int W 0 k m P) ?_
  intro w
  simp only [labelForm, Pi.zero_apply, Real.exp_zero, one_mul]
  have d := (Complex.nonneg_iff.mp
    ((Matrix.le_iff.mp (a (k w)).1).dotProduct_mulVec_nonneg (vecAt P (w ())))).1
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, smul_mulVec, one_mulVec,
    dotProduct_smul, ← Complex.coe_smul, smul_eq_mul, Complex.re_ofReal_mul] at d
  exact (mul_le_mul_of_nonneg_left (b (w ())) p.le).trans (sub_nonneg.mp d)

end CircleRead

#print axioms CircleRead.center_estimate
#print axioms CircleRead.energy_nonneg
#print axioms CircleRead.energy_floor
