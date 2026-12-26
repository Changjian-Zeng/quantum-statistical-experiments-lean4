import QuantumCommon.ReadoutUnit
import QuantumCommon.ReadoutPhase

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical

variable {I : Type} [Fintype I] {x y : I → ℝ} {K c : ℝ}

/-- One isometry for the pure pair, independent of both testing weights. -/
theorem readout_pair (X : Matrix (Fin 2) (Fin 2) ℂ)
    (hnX : ∀ j, ∑ t, ‖X t j‖^2 = 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hn : ∑ i, x i = 1) (hm : ∑ i, y i = 1)
    (hc : ‖∑ t, star (X t 0) * X t 1‖ ≤ 1/2) (hk : 1/2 ≤ K)
    (h : ‖∑ t, star (X t 0) * X t 1‖ ≤ K * ∑ i, Real.sqrt (x i * y i)) :
    ∃ V : Matrix (I ⊕ Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 ∧
      ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
        (∑ t, min (p*‖(V * X) t 0‖^2) (q*‖(V * X) t 1‖^2)) ≤
        2*K^2 * ∑ i, min (p*x i) (q*y i) := by
  obtain ⟨Y,ho,hY,hv⟩ := readout_phase X
  have hnY : ∀ j, ∑ t, ‖Y t j‖^2 = 1 := by
    intro j
    simp_rw [hY]
    exact hnX j
  obtain ⟨V,hV,hh⟩ := readout_unitary_frame Y hnY ho hx hy hn hm (norm_nonneg _) hc hk h
  refine ⟨V,hV,?_⟩
  simpa only [hv V] using hh

end QuantumCommon
