import QuantumCommon.ReadoutMap
import QuantumCommon.ReadoutPrior

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical

variable {I : Type} [Fintype I] {x y : I → ℝ} {K c : ℝ}

theorem readout_unitary_frame (X : Matrix (Fin 2) (Fin 2) ℂ)
    (hnX : ∀ j, ∑ t, ‖X t j‖^2 = 1)
    (ho : ∑ t, star (X t 0) * X t 1 = (c:ℂ))
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hn : ∑ i, x i = 1) (hm : ∑ i, y i = 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1/2) (hk : 1/2 ≤ K)
    (h : c ≤ K * ∑ i, Real.sqrt (x i * y i)) :
    ∃ V : Matrix (I ⊕ Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 ∧
      ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
        (∑ t, min (p*‖(V * X) t 0‖^2) (q*‖(V * X) t 1‖^2)) ≤
        2*K^2 * ∑ i, min (p*x i) (q*y i) := by
  obtain ⟨v,w,hv,hw,hvw,he⟩ := readout_prior hx hy hn hm hc hc' hk h
  let Y : Matrix (I ⊕ Fin 2) (Fin 2) ℂ := Matrix.of fun t j => ![v t, w t] j
  have hnY : ∀ j, ∑ t, ‖Y t j‖ ^ 2 = 1 := by
    intro j
    fin_cases j
    · exact hv
    · exact hw
  have hg := readout_gram_eq X Y hnX hnY (ho.trans hvw.symm)
  obtain ⟨V,hV,hV'⟩ := readout_map X Y (readout_unit X hnX ho hc hc') hg
  refine ⟨V,hV,?_⟩
  rw [hV']
  exact he

end QuantumCommon
