import CircleRigidity

noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace QuantumCommon

def binWeight (N i : ℕ) : ℝ := (N.choose i : ℝ) / 2^N

def binMean (N : ℕ) (h : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (N+1), binWeight N i * h (j+i)

def binG (x : ℝ) : ℝ := x / (1+x)

def binF (N : ℕ) (t : ℝ) : ℝ := binMean N (fun i => binG (2^i * t)) 0

def binH (F : ℕ → ℝ) (j : ℕ) : ℝ := F (j+1) - F j

def binSum (z : ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, z^j

structure BinBounds (N : ℕ) (H : ℕ → ℝ) : Prop where
  pos : ∀ j, 0 < H j
  lo : ∀ j, H j ≤ 2 * H (j+1)
  hi : ∀ j, H (j+1) ≤ 2 * H j
  lower : ∀ j, (1 - 6 / ((N:ℝ)+1))^2 * (H (j+1))^2 ≤ H j * H (j+2)
  upper : ∀ j, H j * H (j+2) ≤ (H (j+1))^2

end QuantumCommon
