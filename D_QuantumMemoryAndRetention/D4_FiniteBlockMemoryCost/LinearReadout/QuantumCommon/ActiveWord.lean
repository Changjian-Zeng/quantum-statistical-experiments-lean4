import QuantumCommon.TapWord

/-! A single nonzero product can visit every active label on a minimal
summand of the auxiliary commutant. -/
noncomputable section
namespace QuantumCommon
open Matrix CatalystCenterPetz
open scoped ComplexOrder MatrixOrder

variable {σ : Type} {a : ℕ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E : Matrix (Fin a) (Fin a) ℂ}

private theorem active_connect (hd : ∀ i, (D i).IsHermitian)
    (he : IsMinProjIn (rowComm D) E) {u : Fin a → ℂ} (hu : u ≠ 0)
    (heu : E *ᵥ u = u) {i : σ} (hi : D i * E ≠ 0) :
    ∃ l : List σ, D i *ᵥ tapWord D l u ≠ 0 := by
  by_contra! hz
  have hle : LinearMap.range E.mulVecLin ≤ LinearMap.ker (D i).mulVecLin := by
    rw [tap_range_eq hd he hu heu]
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    exact hz l
  apply hi
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec, zero_mulVec]
  exact hle ⟨_, rfl⟩

private theorem active_preserved (he : E ∈ rowComm D) (l : List σ) :
    E * (l.map D).prod = (l.map D).prod * E := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    exact Commute.mul_right (he i) ih

/-- The chosen word stays nonzero on the specified summand. Its connecting
subwords may use any labels, including labels outside the finite set. -/
theorem active_word_finset (hd : ∀ i, (D i).IsHermitian)
    (he : IsMinProjIn (rowComm D) E) (s : Finset σ) :
    ∃ l : List σ, (l.map D).prod * E ≠ 0 ∧ ∀ i ∈ s, D i * E ≠ 0 → i ∈ l := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simpa using he.2.1, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨l, hl, hw⟩ := ih
    by_cases hi : D i * E = 0
    · refine ⟨l, hl, fun j hj hn => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hs
      · exact (hn hi).elim
      · exact hw j hs hn
    obtain ⟨x, hx⟩ : ∃ x, ((l.map D).prod * E) *ᵥ x ≠ 0 := by
      by_contra! hz
      exact hl (Matrix.ext_of_mulVec_single fun j => by rw [hz, zero_mulVec])
    have hfix : E *ᵥ (((l.map D).prod * E) *ᵥ x) = ((l.map D).prod * E) *ᵥ x := by
      rw [mulVec_mulVec, ← Matrix.mul_assoc, active_preserved he.1.1,
        Matrix.mul_assoc, he.1.2.2]
    obtain ⟨w, h⟩ := active_connect hd he hx hfix hi
    refine ⟨i :: (w ++ l), ?_, ?_⟩
    · intro hz
      apply h
      rw [tapWord_prod, mulVec_mulVec, mulVec_mulVec]
      simp only [List.map_cons, List.map_append, List.prod_cons, List.prod_append,
        Matrix.mul_assoc] at hz
      rw [Matrix.mul_assoc, hz, zero_mulVec]
    · intro j hj hn
      rcases Finset.mem_insert.mp hj with rfl | hs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (hw j hs hn)))

theorem active_word [Fintype σ] (hd : ∀ i, (D i).PosSemidef)
    (he : IsMinProjIn (rowComm D) E) :
    ∃ l : List σ, (l.map D).prod ≠ 0 ∧ ∀ i, D i * E ≠ 0 → i ∈ l := by
  obtain ⟨l, hl, hw⟩ := active_word_finset (fun i => (hd i).isHermitian) he Finset.univ
  exact ⟨l, fun hz => hl (by rw [hz, Matrix.zero_mul]), fun i => hw i (Finset.mem_univ i)⟩

end QuantumCommon
