import MultiHypCatalysis.SixHypUndecidability

noncomputable section
namespace QuantumSynergy
open MultiHypCatalysis Matrix
variable {h n m d : ℕ}

def RatMat (A : Matrix (Fin n) (Fin m) ℂ) : Prop :=
  ∀ i j, ∃ r : ℚ, A i j = (r : ℂ)

def RatExp (X : Experiment h d) : Prop := ∀ i, RatMat (X i)

def RectExp (W : Matrix (Fin d) (Fin n) ℂ) (P : Fin h → Matrix (Fin n) (Fin n) ℂ)
    (c : Fin h → ℝ) : Experiment h d :=
  fun i => (c i : ℂ) • (W * P i * Wᴴ)

def SameWords (X : Experiment h n) (Y : Experiment h m) : Prop :=
  ∀ w, matWordProd X w ≠ 0 ↔ matWordProd Y w ≠ 0

end QuantumSynergy
