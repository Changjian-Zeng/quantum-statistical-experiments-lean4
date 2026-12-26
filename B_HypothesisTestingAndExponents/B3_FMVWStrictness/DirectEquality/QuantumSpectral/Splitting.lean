import effects.UseEffects

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

def tilt (B M : Space d) (h : ℝ) :=
  matPosRpow B (-h/2) * M * matPosRpow B (-h/2)

structure Splitting (B : Space d) (J : Type) [Fintype J] where
  P : J → Space d
  b : J → ℝ
  nonneg : ∀ j, 0 ≤ b j
  herm : ∀ j, (P j)ᴴ = P j
  idem : ∀ j, P j * P j = P j
  total : ∑ j, P j = 1
  eig : ∀ j, B * P j = (b j : ℂ) • P j
  power : ∀ (s : ℝ), s ≠ 0 → ∀ j, matPosRpow B s * P j = ((b j ^ s : ℝ) : ℂ) • P j

end QuantumSpectral
