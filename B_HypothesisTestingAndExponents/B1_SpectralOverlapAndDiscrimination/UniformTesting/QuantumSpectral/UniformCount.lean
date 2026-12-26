import QuantumSpectral.UniformTypes

/-! Exact representative count from a multiset of tensor indices. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {m : ℕ}

theorem uniform_count {S : Set (Space m)} (hm : 0 < m)
    (hs : IsCompact S) (hne : S.Nonempty) (U : Space m) (hu : Uᴴ * U = 1)
    (h : ∀ X ∈ S, ∃ d : Fin m → ℝ, (∀ i, 0 ≤ d i) ∧
      X = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) (n : ℕ) :
    ∃ f : Fin ((n+m-1).choose (m-1)) → ↥S, ∀ X ∈ S,
      matTensorPow X n ≤ ∑ i, matTensorPow (f i).val n := by
  classical
  have num : Fintype.card (Sym (Fin m) n) = (n+m-1).choose (m-1) := by
    rw [Sym.card_sym_eq_choose,Fintype.card_fin,Nat.add_comm m n]
    have b : n ≤ n+m-1 := by omega
    simpa only [show n+m-1-n = m-1 by omega] using (Nat.choose_symm b).symm
  let e := Fintype.equivFinOfCardEq num
  apply uniform_monomials hs hne U hu h n (fun i j => (e.symm i : Multiset (Fin m)).count j)
  intro z
  exact ⟨e z,fun _ => by rw [e.symm_apply_apply]⟩

end QuantumSpectral

#print axioms QuantumSpectral.uniform_count
