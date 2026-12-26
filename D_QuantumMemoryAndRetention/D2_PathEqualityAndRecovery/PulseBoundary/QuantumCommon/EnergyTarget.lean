import QuantumCommon.EnergyTrace
import QuantumCommon.EnergyWeighted

/-! A common error allowance for weighted spectral tests on the target. -/
namespace QuantumCommon
open Matrix

variable {F Y B : Type} [Fintype F] [Fintype Y] [Fintype B]
  (b : B → ℕ) (S : B → Finset ℕ) (g : B → ℝ) {n : ℕ}
  (C : ∀ x, Matrix Y (Fin (n-2*b x+1)) ℂ)
  (V : B → Matrix Y F ℂ) (Z : Matrix F F ℂ) (m : ℕ) {p t l A ε : ℝ}
  (hp : 0 < p) (hq : p < 1/2) (hn : 0 < n)
  (hb : ∀ x, 2*b x ≤ n) (hi : ∀ x, ∀ i ∈ S x, i ≤ n-2*b x)
  (ht : ∀ x, ∀ i ∈ S x, t+l ≤ spinEnergy p n (b x) + spinSlope p * (i : ℝ))
  (hg : ∀ x, 0 ≤ g x) (hgA : ∑ x, g x ≤ A)
  (hu : ∀ x, (C x)ᴴ * C x = 1)
  (hz : ∀ x, V x * Z * (V x)ᴴ = spinBlock p n (b x) (C x))

include hp hq hn hb hi ht hg hgA hu hz

theorem spin_target_columns (P : B → Matrix Y Y ℂ)
    (hc : ∀ x, P x * C x = C x * diagonal (fun i : Fin (n-2*b x+1) =>
      if i.val ∈ S x then (1 : ℂ) else 0)) :
    Real.sqrt m * Real.exp t *
      ((∑ x, g x * (P x * (V x * Z * (V x)ᴴ)).trace.re) + ε) ≤
      Real.sqrt m / Real.sqrt n * (A * Real.exp (-l) / (1-p/(1-p))) +
        Real.sqrt m * Real.exp t * ε := by
  have he (x : B) : (P x * (V x * Z * (V x)ᴴ)).trace.re =
      ∑ i ∈ S x, spinWeight p n (b x) i := by
    rw [hz]
    exact spin_trace_columns p n _ _ _ _ (hu x) (hi x) (hc x)
  simp_rw [he]
  exact spin_scaled_tail b S g m hp hq hn hb hi ht hg hgA

theorem spin_target_tail :
    Real.sqrt m * Real.exp t *
      ((∑ x, g x * (spinMask (C x) (S x) * (V x * Z * (V x)ᴴ)).trace.re) + ε) ≤
      Real.sqrt m / Real.sqrt n * (A * Real.exp (-l) / (1-p/(1-p))) +
        Real.sqrt m * Real.exp t * ε :=
  spin_target_columns b S g C V Z m hp hq hn hb hi ht hg hgA hu hz
    (fun x => spinMask (C x) (S x)) (fun x => spin_mask_columns _ _ (hu x))

end QuantumCommon
