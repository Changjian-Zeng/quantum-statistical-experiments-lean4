import LaurentApprox
import LabelApprox

noncomputable section
namespace CircleRead
open SphereCalculus SphereMoments MeasureTheory

theorem label_laurent {L : Type} [Fintype L] (k : PhaseLabel L)
    (f : L → (Unit → ℂ) → ℂ) (c : ∀ i, Continuous (f i)) (ε : ℝ) (e : 0 < ε) :
    ∃ P Q : Polynomial ℂ, P.eval 0 = 0 ∧
      (∫ w, ‖f (k.pick w) w - (P.eval (w ()) + star (Q.eval (w ())))‖ ^ 2 ∂directions Unit) < ε := by
  let _ := directions_prob Unit
  have p : 0 < ε / 4 := by positivity
  obtain ⟨g,b,j⟩ := label_approx k f c (ε / 4) p
  obtain ⟨P,Q,r,a⟩ := complex_laurent g b (Real.sqrt (ε / 4)) (Real.sqrt_pos.mpr p)
  let t := fun w : Unit → ℂ => P.eval (w ()) + star (Q.eval (w ()))
  have d : Continuous t := (P.continuous.comp (continuous_apply ())).add
    (Q.continuous.comp (continuous_apply ())).star
  have i := label_sq_int k (fun l w => f l w - t w) (fun l => (c l).sub d)
  have u := label_sq_int k (fun l w => f l w - g w) (fun l => (c l).sub b)
  have v : Integrable (fun _ : Unit → ℂ => ε / 2) (directions Unit) := integrable_const _
  have z : (∫ w, ‖f (k.pick w) w - t w‖ ^ 2 ∂directions Unit) ≤
      ∫ w, 2 * ‖f (k.pick w) w - g w‖ ^ 2 + ε / 2 ∂directions Unit := by
    refine integral_mono_ae i ((u.const_mul 2).add v) ?_
    filter_upwards [directions_unit Unit] with w hw
    have s : ‖g w - t w‖ ^ 2 ≤ ε / 4 :=
      (pow_le_pow_left₀ (norm_nonneg _) (a w hw).le 2).trans_eq (Real.sq_sqrt p.le)
    have q := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub
      (f (k.pick w) w) (g w) (t w)) 2
    change ‖f (k.pick w) w - t w‖ ^ 2 ≤ 2 * ‖f (k.pick w) w - g w‖ ^ 2 + ε / 2
    nlinarith only [s,q,sq_nonneg (‖f (k.pick w) w - g w‖ - ‖g w - t w‖)]
  refine ⟨P,Q,r,z.trans_lt ?_⟩
  rw [integral_add (u.const_mul 2) v, integral_const_mul, integral_const, probReal_univ,
    one_smul]
  linarith only [j]

end CircleRead

#print axioms CircleRead.label_laurent
