import QuantumCommon.OrderDimension
import QuantumCommon.OrderSourceSharedAuto
import QuantumCommon.OrderScaleCos
import QuantumCommon.SingularPairZero
import QuantumCommon.Matched

/-! The lower bound uses arbitrary finite-dimensional quantum
auxiliaries. Repetition amplifies a small fractional slack. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory Filter
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B P : Sq I} {K L S : Sq J} {x y a s : ℝ} {n m : ℕ}

variable {r : ℝ}

theorem floor_dimension_sq (hr : 0 < r) (hm : 0 < m)
    (hgap : (m:ℝ) < r*n) (hsmall : r*n - m ≤ 1)
    (hk : IsQuantumState K) (hl : IsQuantumState L) (hne : K*L ≠ 0)
    (h : fixedBlocks (crossPair ((4/5)^r) ((4/5)^r)) (binaryRows criticalA criticalB)
      (binaryRows K L) n m) :
    (m:ℝ) / (r*n-m) < 200 * (Fintype.card J:ℝ)^2 := by
  let δ := r*n-m
  have hδ : 0 < δ := sub_pos.mpr hgap
  let k := ⌊1/δ⌋₊
  have h₁ : 1 ≤ (k:ℝ) := by
    have hk' : 1 ≤ k := Nat.le_floor (by
      rw [Nat.cast_one,le_div_iff₀ hδ,one_mul]
      exact hsmall)
    exact_mod_cast hk'
  have h₂ : δ*(k:ℝ) ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))
  have h₃ : 1/δ < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  have hu := walk_slack_bound hr hk hl hne h k h₂
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  calc
    _ = (m:ℝ)*(1/δ) := by rw [mul_one_div]
    _ < (m:ℝ)*((k:ℝ)+1) := mul_lt_mul_of_pos_left h₃ hm'
    _ ≤ (m:ℝ)*((k:ℝ)+k) := mul_le_mul_of_nonneg_left (by linarith) hm'.le
    _ ≤ _ := by linarith

theorem floor_dimension_lower (hr : 0 < r) (hm : 0 < m)
    (hgap : (m:ℝ) < r*n) (hsmall : r*n - m ≤ 1)
    (hk : IsQuantumState K) (hl : IsQuantumState L) (hne : K*L ≠ 0)
    (h : fixedBlocks (crossPair ((4/5)^r) ((4/5)^r)) (binaryRows criticalA criticalB)
      (binaryRows K L) n m) :
    √((m:ℝ) / (r*n-m)) < 15 * (Fintype.card J:ℝ) := by
  have he := floor_dimension_sq hr hm hgap hsmall hk hl hne h
  have hp : 0 < r*n-m := sub_pos.mpr hgap
  apply lt_of_le_of_ne (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  intro e
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ)/(r*n-m))
  rw [e] at hsq
  nlinarith

theorem repeated_chain (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (he : x^n ≤ y^m)
    (h : fixedBlocks (crossPair y y) (binaryRows criticalA criticalB)
      (binaryRows K L) 1 1) :
    fixedBlocks (crossPair x x) (binaryRows criticalA criticalB)
      (binaryRows K L) n m := by
  have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2⟩
  have g := (cross_block_law_all hx' hx' hy' hy' n m).1.mpr (Or.inr (Or.inr ⟨he,he⟩))
  have hsrc : ∀ i, (crossPair y y i).trace = 1 := by
    intro i
    fin_cases i
    · exact (crossLeft_state hy').2
    · exact (crossRight_state hy').2
  have htgt : ∀ i, (binaryRows criticalA criticalB i).trace = 1 := by
    intro i
    fin_cases i
    · exact criticalA_state.2
    · exact criticalB_state.2
  have h' := repeat_block (fixed_stable _ _ _ hsrc htgt) h m
  rw [one_mul] at h'
  exact exact_trans (exact_kron g (exact_id (binaryRows K L))) h'

end QuantumCommon
