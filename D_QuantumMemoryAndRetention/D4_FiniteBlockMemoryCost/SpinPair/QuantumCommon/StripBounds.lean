import QuantumCommon.StripDelivery

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q x y r a b ℓ V C c B M γ w t f A l j X : ℝ}
  {n m : ℕ} {J : ℝ → ℝ → ℝ}


def stripInput (p q x y r V F B w : ℝ) (J : ℝ → ℝ → ℝ) (n : ℕ) : Prop :=
  let f := n*V-n/w^2
  ∃ Z : ℝ, |Z-n*r| ≤ F*n/w ∧
    ∀ t : ℝ, f-1/4*min (n/w^2) (√(n*w)) ≤ t → t ≤ f →
    ∀ k : Fin (n/2+1), |(k.val:ℝ)-Z| ≤ √(n*w) →
    B*stripSignal n w (J (t/n) (f/n)) ≤ arcEnvelope n p q x y w t f k

def stripBounds (p q x y r a b ℓ V F : ℝ) (J : ℝ → ℝ → ℝ) : Prop :=
  ∃ C c B M γ W P : ℝ, 0<C ∧ 0<c ∧ 0<B ∧ 0<M ∧ 0<γ ∧
    ∀ w : ℝ, 1 ≤ w → W ≤ w →
      stripRegular V C c w J ∧ ∀ n : ℕ, 0 < n → P < n/w^3 →
      stripInput p q x y r V F B w J n ∧ stripOutput p q x y a b ℓ V M γ w J n

theorem strip_limits {W P : ℝ} (hv : 0 < V) (A C : ℝ) (R : ℕ) :
    ∃ W' P' : ℝ, ∀ {n m : ℕ} {w : ℝ}, n ≤ 2*m → 1 ≤ w → W' ≤ w → P' < n/w^3 →
    W ≤ w ∧ P < n/w^3 ∧ P < m/w^3 ∧ 2/w^2 ≤ V ∧ 16384 ≤ n/w^3 ∧
      8*V ≤ n/w^3 ∧ 2*A ≤ n/w^3 ∧ (R:ℝ) ≤ n/w^2/2 ∧
      C*((R:ℝ)+R) ≤ w ∧ C/w ≤ 1/4 := by
  let W' := max W (max (2/V) (max (C*((R:ℝ)+R)) (4*C)))
  let P' := max P (max (2*P) (max 16384 (max (8*V) (max (2*A) (2*R)))))
  refine ⟨W',P',?_⟩
  intro n m w hn hw hw' hP
  unfold W' at hw'
  unfold P' at hP
  simp only [max_le_iff] at hw'
  simp only [max_lt_iff] at hP
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hw'
  obtain ⟨h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := hP
  have hw₀ : 0 < w := by linarith
  refine ⟨h₁,h₅,?_,?_,h₇.le,h₈.le,h₉.le,?_,h₃,?_⟩
  · have hm : (n:ℝ)/w^3 ≤ 2*(m/w^3) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    linarith
  · rw [div_le_iff₀ (by positivity : 0 < w^2)]
    nlinarith [(div_le_iff₀ hv).mp h₂,mul_le_mul_of_nonneg_left
      (show w ≤ w^2 by nlinarith) hv.le]
  · have hs := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) n) (by positivity : 0<w^2)
      (pow_le_pow_right₀ hw (by decide : 2 ≤ 3))
    linarith
  · rw [div_le_iff₀ hw₀]; linarith

end QuantumCommon
