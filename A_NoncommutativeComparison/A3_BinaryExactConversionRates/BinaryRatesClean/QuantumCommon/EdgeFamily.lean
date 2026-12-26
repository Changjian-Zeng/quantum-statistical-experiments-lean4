import QuantumCommon.SharedWeight
import QuantumCommon.CommonCompare

/-! Commuting binary states with an arbitrarily large ratio of the minimum
of a product to the product of the minima. -/
noncomputable section
namespace QuantumCommon
open QCert

def edgeProfile (a b : Fin 2 → ℝ) (s : ℝ) :=
  pressure (sharedWeight (colMass (1 : Sq (Fin 2))) a b) (sharedRatio a b) s

def edgeMix (x : ℝ) (i : Fin 2) : ℝ := if i = 0 then x else 1-x
def edgeTip (i : Fin 2) : ℝ := if i = 0 then 1 else 0

theorem edge_forward {x : ℝ} (h0 : 0 < x) (s : ℝ) :
    edgeProfile (edgeMix x) edgeTip s = x * Real.exp (s * -Real.log x) := by
  simp [edgeProfile, pressure, Fin.sum_univ_two, sharedWeight, sharedRatio, colMass,
    edgeMix, edgeTip, h0, one_div, Real.log_inv]

theorem edge_backward {x : ℝ} (h0 : 0 < x) (s : ℝ) :
    edgeProfile edgeTip (edgeMix x) s = Real.exp (s * Real.log x) := by
  simp [edgeProfile, pressure, Fin.sum_univ_two, sharedWeight, sharedRatio, colMass,
    edgeMix, edgeTip, h0]

theorem edge_constant {x : ℝ} (h0 : 0 < x) (s : ℝ) :
    edgeProfile (edgeMix x) edgeTip s * edgeProfile edgeTip (edgeMix x) s = x := by
  rw [edge_forward h0, edge_backward h0, mul_assoc, ← Real.exp_add]
  simp

theorem edge_family_explicit (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    (∀ i, 0 ≤ edgeMix x i) ∧ (∀ i, 0 ≤ edgeTip i) ∧
    (∑ i, edgeMix x i) = 1 ∧ (∑ i, edgeTip i) = 1 ∧
    edgeProfile (edgeMix x) edgeTip 0 = x ∧ edgeProfile edgeTip (edgeMix x) 1 = x ∧
    ∀ s ∈ Set.Icc (0:ℝ) 1, x ≤ edgeProfile (edgeMix x) edgeTip s ∧
      x ≤ edgeProfile edgeTip (edgeMix x) s ∧
      edgeProfile (edgeMix x) edgeTip s * edgeProfile edgeTip (edgeMix x) s = x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold edgeMix
    split
    · exact h0.le
    · exact sub_nonneg.mpr h1.le
  · intro i
    unfold edgeTip
    split <;> norm_num
  · simp [Fin.sum_univ_two, edgeMix]
  · simp [edgeTip]
  · simp [edge_forward h0]
  · rw [edge_backward h0, one_mul, Real.exp_log h0]
  · intro s hs
    have hlog := Real.log_nonpos h0.le h1.le
    refine ⟨?_, ?_, edge_constant h0 s⟩
    · rw [edge_forward h0]
      exact le_mul_of_one_le_right h0.le
        (Real.one_le_exp_iff.mpr (mul_nonneg hs.1 (neg_nonneg.mpr hlog)))
    · rw [edge_backward h0]
      calc
        x = Real.exp (1 * Real.log x) := by rw [one_mul, Real.exp_log h0]
        _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hs.2 hlog)

theorem edge_family (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    ∃ a b : Fin 2 → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      (∑ i, a i) = 1 ∧ (∑ i, b i) = 1 ∧ edgeProfile a b 0 = x ∧ edgeProfile b a 1 = x ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, x ≤ edgeProfile a b s ∧ x ≤ edgeProfile b a s ∧
        edgeProfile a b s * edgeProfile b a s = x :=
  ⟨edgeMix x, edgeTip, edge_family_explicit x h0 h1⟩

theorem edge_unbounded (C : ℝ) : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ C * (x*x) < x := by
  have h : (1:ℝ) < |C| + 2 := by linarith [abs_nonneg C]
  have hp : 0 < |C| + 2 := by linarith
  refine ⟨1 / (|C| + 2), by positivity, (div_lt_iff₀ hp).mpr (by linarith), ?_⟩
  have ht : C * (1 / (|C| + 2)) < 1 := by
    rw [← mul_div_assoc, div_lt_iff₀ hp]
    linarith [le_abs_self C]
  rw [← mul_assoc]
  exact mul_lt_of_lt_one_left (by positivity) ht

end QuantumCommon
