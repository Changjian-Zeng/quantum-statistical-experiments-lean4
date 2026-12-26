import QuantumCommon.PrefixRest
import QuantumCommon.PairInstrument

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable [Fintype F] [DecidableEq F]

def spectralState (x : Fin d → F → ℂ) (p : Fin d → ℝ) : Matrix F F ℂ :=
  ∑ i, (p i:ℂ) • vecProj (x i)

/-- The geometric assumptions refer only to the two spectra and their flags. -/
structure PairData (x y a b v z : Fin d → F → ℂ) (p q : Fin d → ℝ)
    (τ : ℝ) (s : Fin d → Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℂ)
    [DecidableRel (weakPrefix x y τ)] : Prop where
  hx : ∑ k, vecProj (x k) = 1
  hy : ∑ k, vecProj (y k) = 1
  nx : ∀ i, ∑ t, ‖x i t‖ ^ 2 = 1
  ny : ∀ i, ∑ t, ‖y i t‖ ^ 2 = 1
  hp : ∀ i, 0 ≤ p i
  hq : ∀ j, 0 ≤ q j
  hd : Antitone p
  he : Antitone q
  ht : τ^2 = 1/(4096*(d : ℝ))
  ax : ∀ l i, l < i → star (x l) ⬝ᵥ a i = 0
  by' : ∀ l j, l < j → star (y l) ⬝ᵥ b j = 0
  ay : ∀ i j, weakPrefix x y τ i j → star (a i) ⬝ᵥ y j = 0
  bx : ∀ i j, weakPrefix x y τ i j → star (x i) ⬝ᵥ b j = 0
  dual : (Matrix.of a)ᵀ * D * ((Matrix.of b)ᵀ)ᴴ = 1
  fa : ∑ i, vecProj (a i) ≤ (2:ℂ) • (1 : Matrix F F ℂ)
  fb : ∑ j, vecProj (b j) ≤ (2:ℂ) • (1 : Matrix F F ℂ)
  na : ∀ i, ∑ t, ‖a i t‖ ^ 2 ≤ 1
  nb : ∀ i, ∑ t, ‖b i t‖ ^ 2 ≤ 1
  hr : ∀ i, ∑ j, (if weakPrefix x y τ i j then s i j else 0) ≤ 3/32
  hc : ∀ j, ∑ i, (if weakPrefix x y τ i j then s i j else 0) ≤ 3/32
  hn : ∀ i j, weakPrefix x y τ i j → 2*‖D i j‖ ≤ s i j
  hs : ∀ i j, weakPrefix x y τ i j → 1/(32*(d : ℝ)) ≤ s i j
  nv : ∀ i, ∑ t, ‖v i t‖ ^ 2 = 1
  nz : ∀ j, ∑ t, ‖z j t‖ ^ 2 = 1
  fv : spectralState v p ≤ (2:ℂ) • spectralState x p
  fz : spectralState z q ≤ (2:ℂ) • spectralState y q
  hij : ∀ i j, weakPrefix x y τ i j → ‖D i j‖ ≤ 2 * ‖star (v i) ⬝ᵥ z j‖

end QuantumCommon
