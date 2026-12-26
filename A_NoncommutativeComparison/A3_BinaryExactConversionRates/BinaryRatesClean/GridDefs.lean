import UseFiniteGrid
noncomputable section
namespace Grid15
open ConsumerShift ConsumerGrid Real
def cdf (h Z : ℝ) (S : ℤ → ℝ) (b : ℝ) : ℝ := S ⌊b/h⌋ / Z

def Window (h : ℝ) (N : ℕ) (s p S : ℤ → ℝ) : Prop :=
  ∀ (j : ℤ) (m : ℕ), m ≤ N →
    S (j+m) ≤ S j + p j * (moment (s j) ((m:ℝ)*h) / moment (s j) h) ∧
    S j + p j * (moment (s j) ((m:ℝ)*h) / moment (s j) h) ≤ S (j+m+1)

def Test (F : ℝ → ℝ) (a K δ : ℝ) : Prop :=
  ∀ b, ∃ u ∈ Set.Icc (-1:ℝ) 1, ∃ c d : ℝ, 0 ≤ d ∧
    ∀ t ∈ Set.Icc a (a+K), F (b+t) ≤ c+d*moment u t ∧ c+d*moment u t ≤ F (b+δ+t)
end Grid15
#print axioms Grid15.cdf
#print axioms Grid15.Window
#print axioms Grid15.Test

