import QuantumCommon.PrefixBound
import QuantumCommon.PrefixFrame

/-! Weighted risk of a test on an ordered pair of decompositions. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

theorem prefix_strong {F : Type} [Fintype F] [DecidableEq F] {d : ℕ}
    (x y : Fin d → F → ℂ) (p q : Fin d → ℝ)
    (hx : ∑ k, vecProj (x k) = 1) (hy : ∑ k, vecProj (y k) = 1)
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k)
    (hd : Antitone p) (hd' : Antitone q) (i j : Fin d)
    {E : Matrix F F ℂ} {u τ : ℝ} (he : E.PosSemidef) (he' : E ≤ 1) (hu : 0 ≤ u)
    (ht : τ^2 ≤ ∑ k ∈ Finset.Iic i, ∑ l ∈ Finset.Iic j, ‖star (x k) ⬝ᵥ y l‖ ^ 2) :
    τ^2 * min (p i) (u*q j) ≤
      2 * ((E * (∑ k, (p k : ℂ) • vecProj (x k))).trace.re +
        u * ((1-E) * (∑ l, (q l : ℂ) • vecProj (y l))).trace.re) := by
  obtain ⟨ha,ha',hP⟩ := prefix_frame x p hx hp hd i
  obtain ⟨hb,hb',hQ⟩ := prefix_frame y q hy hq hd' j
  rw [← prefix_trace] at ht
  exact prefix_bound ha ha' hb hb' he he' (hp i) (hq j) hu hP hQ ht

end QuantumCommon
