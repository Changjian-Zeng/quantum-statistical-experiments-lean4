import QuantumCommon.PrefixStrong
import QuantumCommon.ReadoutBinary

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

theorem test_strong [Fintype F] [DecidableEq F] {I : Type} [Fintype I]
    (x y : Fin d → F → ℂ) (p q : Fin d → ℝ)
    (hx : ∑ k, vecProj (x k) = 1) (hy : ∑ k, vecProj (y k) = 1)
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k)
    (hd : Antitone p) (hd' : Antitone q)
    (M : I → Matrix F F ℂ) (hm : ∀ i, (M i).PosSemidef) (hs : ∑ i, M i = 1)
    (i j : Fin d) {τ u : ℝ} (hu : 0 ≤ u)
    (ht : τ^2 ≤ ∑ k ∈ Finset.Iic i, ∑ l ∈ Finset.Iic j, ‖star (x k) ⬝ᵥ y l‖ ^ 2) :
    τ^2 * min (p i) (u*q j) ≤ 2 * readoutRisk
      (testRow M (∑ k, (p k:ℂ) • vecProj (x k)))
      (testRow M (∑ l, (q l:ℂ) • vecProj (y l))) u := by
  obtain ⟨E,he,he',hh⟩ := test_binary M hm hs (∑ k, (p k:ℂ) • vecProj (x k))
    (∑ l, (q l:ℂ) • vecProj (y l)) u
  rw [hh]
  exact prefix_strong x y p q hx hy hp hq hd hd' i j he he' hu ht

end QuantumCommon
