import QuantumSpectral.PathSpace
noncomputable section
namespace QuantumSpectral

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def tagOf (w : Fin n → ι) : ι → Fin (n+1) := fun i =>
  ⟨(Finset.univ.filter fun j => w j = i).card, Nat.lt_succ_of_le
    (by simpa using Finset.card_le_univ (Finset.univ.filter fun j => w j = i))⟩

def multiplicity (n : ℕ) (q : ι → Fin (n+1)) : ℕ :=
  (Finset.univ.filter fun w : Fin n → ι => tagOf w = q).card

def monomialAt (n : ℕ) (q : ι → Fin (n+1)) (z : ι → ℂ) : ℂ :=
  ∏ i, z i ^ (q i).val

end QuantumSpectral
