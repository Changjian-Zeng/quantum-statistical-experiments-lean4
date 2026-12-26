import ShiftAverage
import ShiftUniform

noncomputable section
namespace SphereCalculus
open Matrix SphereMoments MeasureTheory

theorem avg_shift_mono {p q : (Unit → ℂ) → ℝ} (cp : Continuous p) (cq : Continuous q)
    {ε : ℝ} (d : ∀ w, star w ⬝ᵥ w = 1 → p w ≤ q w + ε) :
    (∫ w, p w ∂directions Unit) ≤ (∫ w, q w ∂directions Unit) + ε := by
  let _ := directions_prob Unit
  have ip : Integrable p (directions Unit) := shell_int fun _ _ => cp.continuousAt
  have iq : Integrable q (directions Unit) := shell_int fun _ _ => cq.continuousAt
  have j : Integrable (fun _ : Unit → ℂ => ε) (directions Unit) := integrable_const _
  have l : (∫ w, q w + ε ∂directions Unit) = (∫ w, q w ∂directions Unit) + ε := by
    rw [integral_add iq j, integral_const, probReal_univ, one_smul]
  rw [← l]
  exact integral_mono_ae ip (iq.add j) ((directions_unit Unit).mono d)

theorem shift_lower {I : Type*} [Fintype I]
    (F : (Unit → ℂ) → (I → ℂ) → ℝ) (c : Continuous (Function.uncurry F)) (a : ℝ)
    (l : ∀ P : I → Polynomial ℂ, (∀ i, (P i).eval 0 = 0) →
      ∀ u : Unit → ℂ, a ≤ ∫ w : Unit → ℂ, F w (fun i => (P i).eval (w ()) * u ())
        ∂directions Unit)
    (g : I → (Unit → ℂ) → ℝ) (b : ∀ i, Continuous (g i))
    (h : ∀ i w, g i w ∈ Set.Icc (0:ℝ) 1) :
    a ≤ ∫ w : Unit → ℂ, (∫ u : Unit → ℂ, F w (fun i => (g i w : ℂ) * u ())
        ∂directions Unit) ∂directions Unit := by
  let _ := directions_prob Unit
  let f := fun w u : Unit → ℂ => F w (fun i => (g i w : ℂ) * u ())
  have cf : Continuous (Function.uncurry f) := by
    refine c.comp (show Continuous (fun p : (Unit → ℂ) × (Unit → ℂ) =>
      (p.1, fun i => (g i p.1 : ℂ) * p.2 ())) from ?_)
    exact continuous_fst.prodMk (continuous_pi fun i =>
      (Complex.continuous_ofReal.comp ((b i).comp continuous_fst)).mul
        ((continuous_apply ()).comp continuous_snd))
  apply le_of_forall_pos_le_add
  intro ε e
  obtain ⟨n, P, hp, t⟩ := shift_uniform F c g b h ε e
  let G := fun u w : Unit → ℂ => f w ((w () ^ n) • u)
  have cg : Continuous (Function.uncurry G) :=
    cf.comp (show Continuous (fun p : (Unit → ℂ) × (Unit → ℂ) =>
      (p.2, (p.2 () ^ n) • p.1)) by fun_prop)
  change a ≤ (∫ w, (∫ u, f w u ∂directions Unit) ∂directions Unit) + ε
  rw [← shift_average f cf n]
  have ha : (∫ _u : Unit → ℂ, a ∂directions Unit) = a := by
    rw [integral_const, probReal_univ, one_smul]
  refine ha.symm.trans_le (avg_shift_mono continuous_const (continuous_avg G cg) ?_)
  intro u hu
  have q : Continuous (fun w : Unit → ℂ => F w (fun i => (P i).eval (w ()) * u ())) :=
    c.comp (continuous_id.prodMk (continuous_pi fun i =>
      ((P i).continuous.comp (continuous_apply ())).mul continuous_const))
  have r : Continuous (G u) :=
    cg.comp (show Continuous (fun w : Unit → ℂ => (u,w)) by fun_prop)
  exact (l P hp u).trans (avg_shift_mono q r (fun w hw => t w u hw hu))

end SphereCalculus

#print axioms SphereCalculus.avg_shift_mono
#print axioms SphereCalculus.shift_lower
