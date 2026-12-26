import TraceFunctional

noncomputable section
namespace ArcOrder
open Matrix QCert

theorem hermitian_functional {O : Type} [Fintype O] [DecidableEq O] (f : Sq O →L[ℝ] ℝ) :
    ∃ H : Sq O, H.IsHermitian ∧ ∀ X : Sq O, X.IsHermitian → f X = (H * X).trace.re := by
  obtain ⟨A, rep⟩ := trace_representation f.toLinearMap
  obtain ⟨H, h, e⟩ := trace_hermitian_part A
  exact ⟨H, h, fun X p => (rep X).trans (e X p)⟩

end ArcOrder
#print axioms ArcOrder.hermitian_functional
