import QuantumFlags.MaskWords

/-! Split a word indexed by a disjoint union into its fixed and occupied
parts. Encoding the latter by its mask gives the original input alphabet. -/
noncomputable section
namespace QuantumFlags

private def splitInput (m n : ℕ) :
    (Σ s : Finset (Fin n), ((Fin m ⊕ ↥s) → Fin 4)) ≃
    ((Fin m → Fin 4) × (Σ s : Finset (Fin n), (↥s → Fin 4))) where
  toFun w := (fun i => w.2 (.inl i), ⟨w.1, fun i => w.2 (.inr i)⟩)
  invFun w := ⟨w.2.1, Sum.elim w.1 w.2.2⟩
  left_inv := by
    rintro ⟨s,v⟩
    apply congrArg (fun u : (Fin m ⊕ ↥s) → Fin 4 =>
      (⟨s,u⟩ : Σ t : Finset (Fin n), ((Fin m ⊕ ↥t) → Fin 4)))
    funext i
    cases i <;> rfl
  right_inv := by
    rintro ⟨x,s,y⟩
    rfl

def packedInput :
    (Σ s : Finset (Fin 28), ((Fin 14 ⊕ ↥s) → Fin 4)) ≃
      ((Fin 14 → Fin 4) × (Fin 28 → Fin 5)) :=
  (splitInput 14 28).trans (Equiv.prodCongr (Equiv.refl _) (maskWord 28))

theorem packed_input_law (a : Fin 4 → ℝ) (s : Finset (Fin 28))
    (v : (Fin 14 ⊕ ↥s) → Fin 4) :
    jointLaw (wordLaw 14 a) (wordLaw 28 (sourceWeight a)) (packedInput ⟨s,v⟩) =
      ((4/15 : ℝ)^s.card * (11/15 : ℝ)^(28-s.card)) * ∏ j, a (v j) := by
  change wordLaw 14 a (fun i => v (.inl i)) *
    wordLaw 28 (sourceWeight a) (maskWord 28 ⟨s, fun i => v (.inr i)⟩) = _
  rw [source_law, mask_probability, show (1 : ℝ) - 4/15 = 11/15 by norm_num,
    Fintype.prod_sum_type, mul_left_comm]
  rfl

theorem packed_output_law (a : Fin 4 → ℝ) (s : Finset (Fin 29)) (v : ↥s → Fin 4) :
    wordLaw 29 (labelLaw a) (maskWord 29 ⟨s,v⟩) =
      ((11/15 : ℝ)^s.card * (4/15 : ℝ)^(29-s.card)) * ∏ j, a (v j) := by
  rw [target_law, mask_probability, show (1 : ℝ) - 11/15 = 4/15 by norm_num]

end QuantumFlags
