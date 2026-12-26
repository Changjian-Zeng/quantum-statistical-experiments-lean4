import QuantumCommon.UnequalBranch
import QuantumCommon.ReadoutMap
import QuantumCommon.ReadoutPhase
import QuantumCommon.ReadoutGram
import QuantumCommon.RiskData

/-! A prescribed pair of partial distributions is realized by a single isometry. -/
noncomputable section
namespace QuantumCommon
open Matrix

variable {I : Type} [Fintype I] {s t : ℝ} {c : ℂ}

private theorem unequal_fidelity (α β : I → ℝ) (hs : 0 < s) (ht : 0 < t)
    (ha : ∀ i, 0 ≤ α i) (hb : ∀ i, 0 ≤ β i)
    (hf : ∑ i, Real.sqrt (α i * β i) = ‖c‖) :
    (∑ i, Real.sqrt (α i / s * (β i / t))) =
      ‖c / ((Real.sqrt s : ℂ) * (Real.sqrt t : ℂ))‖ := by
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hs), abs_of_pos (Real.sqrt_pos.mpr ht),
    ← hf, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_mul_div_comm, Real.sqrt_div (mul_nonneg (ha i) (hb i)), Real.sqrt_mul hs.le]

private theorem unequal_private (α β : I → ℝ) (U : Matrix (I ⊕ Fin 2) (Fin 2) ℂ)
    (hs : 0 < s) (ht : 0 < t)
    (hl : ∀ i, s * ‖U (.inl i) 0‖^2 = α i ∧ t * ‖U (.inl i) 1‖^2 = β i)
    (hr : ∀ j, ‖U (.inr j) 0‖ = 0 ∨ ‖U (.inr j) 1‖ = 0)
    (p q u : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) :
    readoutRisk (fun l => p * (s * ‖U l 0‖^2)) (fun l => q * (t * ‖U l 1‖^2)) u =
      readoutRisk (fun i => p * α i) (fun i => q * β i) u := by
  unfold readoutRisk
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := Finset.univ (α := Fin 2)) ?_, add_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    change min (p * (s * ‖U (.inl i) 0‖^2)) (u * (q * (t * ‖U (.inl i) 1‖^2))) = _
    rw [(hl i).1, (hl i).2]
  · intro j _
    change min (p * (s * ‖U (.inr j) 0‖^2)) (u * (q * (t * ‖U (.inr j) 1‖^2))) = 0
    rcases hr j with h | h
    · rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero, min_eq_left (by positivity)]
    rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero, mul_zero,
      min_eq_right (by positivity)]

theorem unequal_realize (α β : I → ℝ) (hs : 0 < s) (ht : 0 < t)
    (hc : 4 * ‖c‖^2 ≤ s*t) (ha : ∀ i, 0 ≤ α i) (hb : ∀ i, 0 ≤ β i)
    (ha' : ∑ i, α i ≤ s) (hb' : ∑ i, β i ≤ t)
    (hf : ∑ i, Real.sqrt (α i * β i) = ‖c‖) :
    ∃ V : Matrix (I ⊕ Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 ∧
      let U := V * pairColumn 1 (c / ((Real.sqrt s : ℂ) * (Real.sqrt t : ℂ)))
      (∀ i, s * ‖U (.inl i) 0‖^2 = α i ∧ t * ‖U (.inl i) 1‖^2 = β i) ∧
      (∀ j, ‖U (.inr j) 0‖ = 0 ∨ ‖U (.inr j) 1‖ = 0) ∧
      ∀ p q u : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ u →
        readoutRisk (fun l => p * (s * ‖U l 0‖^2)) (fun l => q * (t * ‖U l 1‖^2)) u =
          readoutRisk (fun i => p * α i) (fun i => q * β i) u := by
  let z := c / ((Real.sqrt s : ℂ) * (Real.sqrt t : ℂ))
  let X := pairColumn 1 z
  obtain ⟨hn,hz,hbnd⟩ := pair_column zero_lt_one (unequal_scale hs ht hc)
  have hx : ∑ i, star (X i 0) * X i 1 = z := by
    simpa only [Complex.ofReal_one, div_one] using hz
  obtain ⟨A,hA,hN,hM⟩ := readout_phase X
  rw [hx] at hA
  have hnA : ∀ j, ∑ i, ‖A i j‖^2 = 1 := by
    intro j
    simp_rw [hN]
    exact hn j
  have hz' : ‖z‖ ≤ 1/2 := by simpa only [Complex.ofReal_one, div_one] using hbnd
  have hu := readout_unit A hnA hA (norm_nonneg _) hz'
  obtain ⟨v,w,hv,hw,hvw,hl,hr⟩ := readout_gram
    (a := fun i => α i / s) (b := fun i => β i / t)
    (fun i => div_nonneg (ha i) hs.le) (fun i => div_nonneg (hb i) ht.le)
    (by rw [← Finset.sum_div]; exact (div_le_one hs).mpr ha')
    (by rw [← Finset.sum_div]; exact (div_le_one ht).mpr hb')
  rw [unequal_fidelity α β hs ht ha hb hf] at hvw
  let Y : Matrix (I ⊕ Fin 2) (Fin 2) ℂ := Matrix.of fun i j => ![v i, w i] j
  have hnY : ∀ j, ∑ i, ‖Y i j‖ ^ 2 = 1 := by
    intro j
    fin_cases j
    · exact hv
    · exact hw
  obtain ⟨V,hV,hE⟩ := readout_map A Y hu (readout_gram_eq A Y hnA hnY (hA.trans hvw.symm))
  have he (i j) : ‖(V * X) i j‖ = ‖Y i j‖ := by rw [← hM V, hE]
  have h₁ (i) : s * ‖(V * X) (.inl i) 0‖^2 = α i ∧ t * ‖(V * X) (.inl i) 1‖^2 = β i := by
    rw [he, he]
    change s * ‖v (.inl i)‖^2 = α i ∧ t * ‖w (.inl i)‖^2 = β i
    rw [(hl i).1, (hl i).2, mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ ht.ne']
    exact ⟨rfl,rfl⟩
  have h₂ (j) : ‖(V * X) (.inr j) 0‖ = 0 ∨ ‖(V * X) (.inr j) 1‖ = 0 := by
    rw [he, he]
    change ‖v (.inr j)‖ = 0 ∨ ‖w (.inr j)‖ = 0
    exact (hr j).imp norm_eq_zero.mpr norm_eq_zero.mpr
  exact ⟨V,hV,h₁,h₂,unequal_private α β (V * X) hs ht h₁ h₂⟩

end QuantumCommon
