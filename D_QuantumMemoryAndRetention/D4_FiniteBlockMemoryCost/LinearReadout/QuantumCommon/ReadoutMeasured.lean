import QuantumCommon.ReadoutEnd
import QuantumCommon.ReadoutTest

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}
variable {F : Type} [Fintype F] [DecidableEq F]

open Real
open scoped Classical

variable {I : Type} [Fintype I] {K : ℝ}

/-- Transform an arbitrary old measurement into one isometric readout of
a new qubit pair, with a bound simultaneous in both prior weights. -/
theorem readout_measured (X : Matrix (Fin 2) (Fin 2) ℂ)
    (hnX : ∀ j, ∑ t, ‖X t j‖^2 = 1) {v w : F → ℂ}
    (hv : ∑ t, ‖v t‖^2 = 1) (hw : ∑ t, ‖w t‖^2 = 1)
    (hc : ‖∑ t, star (X t 0) * X t 1‖ ≤ 1/2) (hk : 1/2 ≤ K)
    (h : ‖∑ t, star (X t 0) * X t 1‖ ≤ K * ‖star v ⬝ᵥ w‖)
    (M : I → Matrix F F ℂ) (hm : ∀ i, (M i).PosSemidef) (hs : ∑ i, M i = 1) :
    ∃ V : Matrix (I ⊕ Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 ∧
      ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
        (∑ t, min (p*‖(V * X) t 0‖^2) (q*‖(V * X) t 1‖^2)) ≤
        2*K^2 * ∑ i, min (p*readoutLaw M v i) (q*readoutLaw M w i) := by
  obtain ⟨hx,hn⟩ := readout_prob hm hs hv
  obtain ⟨hy,hq⟩ := readout_prob hm hs hw
  exact readout_pair X hnX hx hy hn hq hc hk
    (h.trans (mul_le_mul_of_nonneg_left (readout_fidelity hm hs v w) (by linarith)))

end QuantumCommon
