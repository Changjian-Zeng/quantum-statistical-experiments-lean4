import LatticeReturn

noncomputable section
namespace SymmetricReturn
open LatticeReturn AuxiliaryRadius FlagCriteria.Radius Real Filter Topology Matrix QuantumCommon
set_option maxHeartbeats 1200000

structure Profile (m : ℕ) where
  p : Fin m → ℝ
  y : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  flip : Equiv.Perm (Fin m)
  weight : ∀ i, p (flip i) = p i
  reflect : ∀ i, y (flip i) = -y i

namespace Profile
variable {m : ℕ} (P : Profile m)

def shift (n : ℕ) (i : Fin m) : ℤ := nearest (P.y i * √(n:ℝ))
def rows (n : ℕ) (i : Fin 2) := row P.p (if i = 0 then lattice P.y n else -(lattice P.y n))
def aux (n : ℕ) := classicalRegister (P.rows n)
def bound (A : ℝ) := ∀ i, |P.y i| ≤ A
def mix (v x : ℝ) := ∑ i, P.p i * curve v (x-P.y i)
def strict (u v B : ℝ) := ∀ x : ℝ, P.mix u x < exp B * P.mix v x
def sumAt (E : Step) (n N : ℕ) (j : ℤ) :=
  ∑ i, P.p i * E.W N (j - P.shift n i)
def tests (C D : Step) (J A : ℝ) (d n : ℕ) : Prop :=
  ∀ j : ℤ, 0 ≤ j → (j:ℝ) ≤ ((n-d:ℕ):ℝ) + (A * √(n:ℝ)+1) →
    P.sumAt C n n j ≤ exp ((d:ℝ)*J) * P.sumAt D n (n-d) j

theorem reflect_shift (n : ℕ) (i : Fin m) : P.shift n (P.flip i) = -P.shift n i := by
  rw [shift,P.reflect,neg_mul,nearest_neg,shift]
theorem part (n : ℕ) : partition P.p (-(lattice P.y n)) = partition P.p (lattice P.y n) :=
  partition_reflect P.flip P.weight (lattice_neg P.flip P.reflect n)
include P in
theorem size : 0 < m := by
  by_contra! h
  have t := P.total
  obtain rfl := Nat.eq_zero_of_le_zero h
  simp at t
end Profile
end SymmetricReturn
