import QuantumCommon.ChoiceRate

/-! A logical counterexample to moving the choice outside the endpoint.
This example is a family of block relations, not a quantum construction. -/
namespace QuantumCommon

def periodicBlocks (j n m : ℕ) : Prop := m < n ∨ (m = n ∧ (j+2) ∣ n)

theorem periodic_stable (j : ℕ) : BlockStable (periodicBlocks j) := by
  constructor
  · intro n
    by_cases h : n = 0
    · subst n; exact Or.inr ⟨rfl,dvd_zero _⟩
    · exact Or.inl (by omega)
  · intro n m k l h g
    rcases h with h | ⟨rfl,h⟩ <;> rcases g with g | ⟨rfl,g⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨rfl, dvd_add h g⟩
  · intro n m k h g
    by_cases e : k = m
    · subst k; exact h
    · rcases h with h|⟨h,_⟩ <;> exact Or.inl (by omega)

theorem choice_endpoint_counterexample :
    (∀ j, BlockStable (periodicBlocks j)) ∧
    1 ∈ eventualRates (varyingBlocks periodicBlocks) ∧
    1 ∉ oneChoiceRates periodicBlocks := by
  refine ⟨periodic_stable,⟨zero_le_one,2,?_⟩,?_⟩
  · intro n hn
    rw [one_mul, Nat.floor_natCast]
    exact ⟨n-2,Or.inr ⟨rfl,by rw [Nat.sub_add_cancel hn]⟩⟩
  · rintro ⟨j,_,N,hN⟩
    have h := hN ((j+2)*N+1) (by nlinarith)
    rw [one_mul, Nat.floor_natCast] at h
    rcases h with h|⟨_,h⟩
    · exact lt_irrefl _ h
    · have hd : j+2 ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_right (j+2) N)).mpr h
      have := Nat.le_of_dvd (by decide : 0 < 1) hd
      omega

end QuantumCommon
