import QuantumCommon.MaskCompare
import QuantumCommon.MaskScale

/-! The common-support mass is attained by a single substate after
a finite rescaling of the second operator, even at singular endpoints. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
  {V A B : Sq I} {a b : I → ℝ}

noncomputable def shortBlock (V : Sq I) (a b : I → ℝ) : Sq I :=
  V * diagonal (fun i => if 0 < b i then (a i : ℂ) else 0) * Vᴴ

theorem shortBlock_bounds (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ea : A = V * diagonal (fun i => (a i : ℂ)) * Vᴴ)
    (eb : B = V * diagonal (fun i => (b i : ℂ)) * Vᴴ) :
    ∃ t : ℝ, (shortBlock V a b).PosSemidef ∧ (A-shortBlock V a b).PosSemidef ∧
      ((Real.exp t : ℂ) • B-shortBlock V a b).PosSemidef ∧
      (shortBlock V a b).trace.re = pressure (sharedWeight (colMass V) a b) (sharedRatio a b) 0 := by
  let f := fun i => if 0 < b i then a i else 0
  have he : shortBlock V a b = V * diagonal (fun i => (f i : ℂ)) * Vᴴ := by
    unfold shortBlock
    congr 3
    funext i
    by_cases h : 0 < b i <;> simp [f, h]
  rw [he]
  let r := ∑ i, a i / b i
  have hnn (i : I) : 0 ≤ a i / b i := div_nonneg (ha i) (hb i)
  have hr : 0 ≤ r := Finset.sum_nonneg fun i _ => hnn i
  let t := Real.log (r + 1)
  have ht : Real.exp t = r + 1 := Real.exp_log (by linarith)
  have hf (i : I) : 0 ≤ f i := by
    unfold f
    split
    · exact ha i
    · exact le_rfl
  have hfa (i : I) : f i ≤ a i := by
    unfold f
    split
    · exact le_rfl
    · exact ha i
  have hfb (i : I) : f i ≤ Real.exp t * b i := by
    unfold f
    split
    · rename_i h
      have hle : a i / b i ≤ r :=
        Finset.single_le_sum (f := fun j => a j / b j) (fun j _ => hnn j) (Finset.mem_univ i)
      exact (div_le_iff₀ h).mp (by rw [ht]; linarith)
    · exact mul_nonneg (Real.exp_pos _).le (hb i)
  refine ⟨t, mask_positive V f hf, ?_, ?_, ?_⟩
  · rw [ea]
    exact mask_difference V a f hfa
  · rw [scaled_diag eb t]
    exact mask_difference V (fun i => Real.exp t * b i) f hfb
  · rw [trace_congruence, pressure]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (ha i).eq_or_lt with h | h
    · simp [f, sharedWeight, ← h]
    · simp [colMass, f, sharedWeight, h, mul_ite]

theorem endpoint_witness (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ea : A = V * diagonal (fun i => (a i : ℂ)) * Vᴴ)
    (eb : B = V * diagonal (fun i => (b i : ℂ)) * Vᴴ) :
    ∃ (Z : Sq I) (t : ℝ), Z.PosSemidef ∧ (A-Z).PosSemidef ∧
      ((Real.exp t : ℂ) • B-Z).PosSemidef ∧
      Z.trace.re = pressure (sharedWeight (colMass V) a b) (sharedRatio a b) 0 := by
  obtain ⟨t,ht⟩ := shortBlock_bounds ha hb ea eb
  exact ⟨shortBlock V a b,t,ht⟩

end QuantumCommon