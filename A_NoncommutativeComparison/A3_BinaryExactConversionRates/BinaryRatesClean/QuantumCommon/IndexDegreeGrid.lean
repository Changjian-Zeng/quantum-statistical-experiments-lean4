import QuantumCommon.IndexDegreeWeights

/-! An equally spaced finite grid in the unit interval identifies the frequency weights. -/
noncomputable section
namespace QuantumCommon
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Positive rescaling of an integer grid gives samples in the unit interval. -/
theorem indexSum_weight_eq_on_grid (w a : ι → ℝ) (v b : κ → ℝ)
    (N : ℕ) (hN : 0 < N) (hcard : Fintype.card ι + Fintype.card κ ≤ N)
    (h : ∀ n : ℕ, n < N →
      (∑ i, w i * Real.exp (a i * ((n : ℝ) / N))) = ∑ j, v j * Real.exp (b j * ((n : ℝ) / N)))
    (x : ℝ) : (∑ i with a i = x, w i) = ∑ j with b j = x, v j := by
  let A := fun i => a i / (N : ℝ)
  let B := fun j => b j / (N : ℝ)
  let S := Finset.univ.image A ∪ Finset.univ.image B
  have hS : S.card ≤ N := by
    apply le_trans (Finset.card_union_le _ _)
    refine (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans ?_
    simpa using hcard
  have hN' : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have H := indexSum_weight_eq_of_samples w A v B S
    (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem A (Finset.mem_univ i)))
    (fun j => Finset.mem_union_right _ (Finset.mem_image_of_mem B (Finset.mem_univ j)))
  have he : ∀ n : ℕ, n < S.card →
      (∑ i, w i * Real.exp (A i * (n : ℝ))) = ∑ j, v j * Real.exp (B j * (n : ℝ)) := by
    intro n hn
    simpa only [A, B, div_mul_eq_mul_div, mul_div_assoc] using h n (hn.trans_le hS)
  simpa only [A, B, div_left_inj₀ hN'] using H he (x / N)

theorem indexSum_weight_eq_on_Icc (w a : ι → ℝ) (v b : κ → ℝ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1,
      (∑ i, w i * Real.exp (a i * t)) = ∑ j, v j * Real.exp (b j * t))
    (x : ℝ) : (∑ i with a i = x, w i) = ∑ j with b j = x, v j := by
  let N := Fintype.card ι + Fintype.card κ + 1
  have hN : 0 < N := Nat.succ_pos _
  apply indexSum_weight_eq_on_grid w a v b N hN (Nat.le_succ _)
  intro n hn
  exact h _ ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hn.le)⟩

end QuantumCommon
