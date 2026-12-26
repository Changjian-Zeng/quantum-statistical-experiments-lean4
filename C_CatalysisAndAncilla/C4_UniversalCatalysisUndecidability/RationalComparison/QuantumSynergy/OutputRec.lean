import QuantumSynergy.CodeData

namespace QuantumSynergy
open Matrix

theorem output_rec {α : Type} [Primcodable α] (s : ℕ)
    (V : α → CodeMat (Ambient s) (Size s)) (hv : Computable V) :
    ∃ F : α → CodeTable (Ambient s), Computable F ∧
      ∀ x, readCode (F x) = assemble s (unpack (V x)) := by
  choose code spec using (show ∀ q : ℚ, ∃ t, value t = q from value_surjective)
  let F (x : α) : CodeTable (Ambient s) := fun i a b =>
    ttimes (code ((1 : ℚ) / widthCode s i)) (tSum fun j =>
      ttimes (tSum fun k => ttimes (V x a k) (code (projCode s i k j))) (V x b j))
  have entry (a : Fin (Ambient s)) (k : Fin (Size s)) : Computable fun x => V x a k :=
    Computable.fin_app.comp (Computable.fin_app.comp hv (Computable.const a)) (Computable.const k)
  refine ⟨F, ?_, ?_⟩
  · unfold F
    apply finite_vector
    intro i
    apply finite_vector
    intro a
    apply finite_vector
    intro b
    refine prim_times.to_comp.comp (Computable.const _) ?_
    apply comp_sum
    intro j
    refine prim_times.to_comp.comp ?_ (entry b j)
    apply comp_sum
    intro k
    exact prim_times.to_comp.comp (entry a k) (Computable.const _)
  · intro x
    funext i
    ext a b
    simp only [F, readCode, unpack, Matrix.of_apply, assemble, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, value_times, value_sum, spec]

end QuantumSynergy
