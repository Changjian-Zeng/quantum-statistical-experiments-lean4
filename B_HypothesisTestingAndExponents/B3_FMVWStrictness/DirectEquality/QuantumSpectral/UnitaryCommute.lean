import QuantumSpectral.UnitaryGroupPower
import QuantumSpectral.OrbitFlat
import QuantumSpectral.WordDegree

namespace QuantumSpectral
open Matrix ZeroInterDuality

/-- Commuting with unitary powers suffices for commuting with left
multiplication by the adjoint of every tensor power. -/
theorem unitary_commute {m n : ℕ} {P : Mat (Fin (m^n) × Fin (m^n))}
    (h : ∀ g ∈ unitaryPowers m n, Commute P (leftMat g)) (X : Space m) :
    Commute P (leftMat (matTensorPow X n)ᴴ) := by
  have he (g : Space (m^n)) (hg : g ∈ Submodule.span ℂ (unitaryPowers m n)) :
      Commute P (leftMat g) := by
    induction hg using Submodule.span_induction with
    | mem g hg => exact h g hg
    | zero =>
      change Commute P (leftMatLinear (m^n) 0)
      rw [map_zero]
      exact Commute.zero_right P
    | add _ _ _ _ ha hb =>
      rw [leftMat_add]
      exact ha.add_right hb
    | smul c g _ ha =>
      rw [leftMat_smul, commute_iff_eq, Matrix.mul_smul, Matrix.smul_mul, ha.eq]
  rw [word_adj]
  exact he _ (unitary_span Xᴴ n)

/-- Forgetting the fixed total multiplicity embeds the joint types
into the full box of count vectors. -/
theorem multichoose_bound (m n : ℕ) : Nat.multichoose (m^2) n ≤ (n+1)^(m^2) := by
  let f (s : Sym (Fin (m^2)) n) (i : Fin (m^2)) : Fin (n+1) :=
    ⟨s.val.count i, Nat.lt_succ_of_le ((Multiset.count_le_card i s.val).trans_eq s.property)⟩
  have hi : Function.Injective f := by
    intro s t e
    apply Subtype.ext
    exact Multiset.ext.mpr (fun i => congrArg Fin.val (congrFun e i))
  have h := Fintype.card_le_of_injective f hi
  rw [Sym.card_sym_eq_multichoose, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  exact h

end QuantumSpectral
