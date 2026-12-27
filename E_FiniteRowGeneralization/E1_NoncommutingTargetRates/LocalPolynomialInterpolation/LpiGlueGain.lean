import CentralTargetRates

namespace LocalPolynomialInterpolation
open Finset MvPolynomial SymmetricCondition

variable {σ T ι : Type}
local notation "Poly" => MvPolynomial σ ℂ
def GlueStep (I : T → Ideal Poly) (s : Finset T) (j : T) : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∃ A : ℝ, 1 ≤ A ∧
    ∀ (n l : ℕ) (p : Poly), p.IsHomogeneous n →
      (∀ i ∈ s, p ∈ (I i ⊔ I j)^(c*l)) →
      ∃ r : Poly, r.IsHomogeneous n ∧
        Mass (Scale 1) r ≤ A^(n+l+1)*Mass (Scale 1) p ∧
        (∀ i ∈ s, r ∈ (I i)^l) ∧ p-r ∈ (I j)^l

theorem glue_gain {A B M x : ℝ} {u : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hM : 0 ≤ M) (hu : 1 ≤ u) (hx : x ≤ B^u*M) :
    x + A^u*(M+x) ≤ (3*A*B)^u*M := by
  have h := one_le_pow₀ hA (n := u)
  have g := one_le_pow₀ hB (n := u)
  have hm := le_mul_of_one_le_left hM g
  have hb := hM.trans hm
  have hf : (3:ℝ) ≤ 3^u := by simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ (3:ℝ)) hu
  calc
    _ ≤ B^u*M + A^u*(B^u*M+B^u*M) := by gcongr
    _ ≤ A^u*(B^u*M) + A^u*(B^u*M+B^u*M) := add_le_add (le_mul_of_one_le_left hb h) le_rfl
    _ = 3 * A^u * B^u * M := by ring
    _ ≤ 3^u * A^u * B^u * M := by gcongr
    _ = _ := by rw [mul_pow, mul_pow]

end LocalPolynomialInterpolation
