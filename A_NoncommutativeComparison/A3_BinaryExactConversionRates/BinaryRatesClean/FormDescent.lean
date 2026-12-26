import LayerConclusion
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
namespace NearForms

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem form_lift {f : V →ₗ[ℂ] ℂ} {T : V →ₗ[ℂ] W}
    (h : LinearMap.ker T ≤ LinearMap.ker f) :
    ∃ l : W →ₗ[ℂ] ℂ, ∀ v, l (T v) = f v := by
  have hk : LinearMap.ker T.rangeRestrict ≤ LinearMap.ker f := by
    rwa [LinearMap.ker_rangeRestrict]
  let g : LinearMap.range T →ₗ[ℂ] ℂ :=
    LinearMap.liftOfSurjective T.surjective_rangeRestrict ⟨f, hk⟩
  obtain ⟨l, e⟩ := g.exists_extend
  refine ⟨l, fun v => ?_⟩
  change (l.comp (LinearMap.range T).subtype) (T.rangeRestrict v) = f v
  rw [e]
  exact LinearMap.equivOfSurjective_apply T.surjective_rangeRestrict hk

theorem form_descent {f : V →ₗ[ℂ] ℂ} {T : V →ₗ[ℂ] W} {x : W} {u : ℂ}
    (h : ∀ (v : V) (z : ℂ), T v = z • x → f v = z * u) :
    ∃ l : W →ₗ[ℂ] ℂ, l x = u ∧ ∀ v, l (T v) = f v := by
  let A := T.coprod (LinearMap.toSpanSingleton ℂ W x)
  let B := f.coprod (LinearMap.toSpanSingleton ℂ ℂ u)
  have hk : LinearMap.ker A ≤ LinearMap.ker B := by
    rintro ⟨v, z⟩ hz
    change T v + z • x = 0 at hz
    change f v + z * u = 0
    have eq : T v = (-z) • x := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hz
    rw [h v (-z) eq, neg_mul, neg_add_cancel]
  obtain ⟨l, e⟩ := form_lift hk
  refine ⟨l, ?_, fun v => ?_⟩
  · simpa [A, B] using e (0, 1)
  · simpa [A, B] using e (v, 0)

end NearForms
#print axioms NearForms.form_lift
#print axioms NearForms.form_descent
