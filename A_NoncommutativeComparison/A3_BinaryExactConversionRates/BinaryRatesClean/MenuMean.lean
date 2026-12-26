import FiniteEnvelope

noncomputable section
namespace SphereCalculus
open Matrix SphereMoments MeasureTheory

theorem menu_iff {I : Type*} {g : (Unit → ℂ) → ℝ} {f : I → (Unit → ℂ) → ℝ}
    (b : Continuous g) (c : ∀ i, Continuous (f i)) (l : ∀ i w, g w ≤ f i w)
    (a : ∀ ε : ℝ, 0 < ε → ∀ w, star w ⬝ᵥ w = 1 → ∃ i, f i w < g w + ε) (q : ℝ) :
    q ≤ (∫ w, g w ∂directions Unit) ↔
      ∀ s : Finset I, ∀ h : s.Nonempty, q ≤ ∫ w, s.inf' h (fun i => f i w) ∂directions Unit := by
  let _ := directions_prob Unit
  have ig : Integrable g (directions Unit) := shell_int fun _ _ => b.continuousAt
  have im (s : Finset I) (h : s.Nonempty) :
      Integrable (fun w => s.inf' h (fun i => f i w)) (directions Unit) :=
    shell_int fun _ _ =>
      (Continuous.finset_inf'_apply (f := f) h (fun i _ => c i)).continuousAt
  constructor
  · intro r s h
    exact r.trans (integral_mono ig (im s h) fun w => Finset.le_inf' h _ (fun i _ => l i w))
  · intro r
    apply le_of_forall_pos_le_add
    intro ε e
    obtain ⟨s,h,u⟩ := finite_envelope b c ε e (a ε e)
    have j : Integrable (fun _ : Unit → ℂ => ε) (directions Unit) := integrable_const _
    have d : (∫ w, g w + ε ∂directions Unit) = (∫ w, g w ∂directions Unit) + ε := by
      rw [integral_add ig j, integral_const, probReal_univ, one_smul]
    rw [← d]
    refine (r s h).trans (integral_mono_ae (im s h) (ig.add j) ?_)
    filter_upwards [directions_unit Unit] with w hw
    obtain ⟨i, hi, t⟩ := u w hw
    exact (Finset.inf'_le (fun k => f k w) hi).trans t.le

end SphereCalculus

#print axioms SphereCalculus.menu_iff
