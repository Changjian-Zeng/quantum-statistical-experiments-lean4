import QuantumCommon.TriangleEnvelope
import QuantumCommon.DecisionSep
import QuantumCommon.RiskData

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I O : Type} [Fintype I] [Fintype O] [Nonempty I]

private theorem envelope_sum {A B : ℝ} {n : ℕ} {w u : Fin n → ℝ} {a b : I → ℝ}
    (h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      Finset.univ.sup' Finset.univ_nonempty (fun i => a i*x + b i*y) =
      A*x + B*y - ∑ k, w k * min x (u k*y))
    {X Y : O → ℝ} (hx : ∀ t, 0 ≤ X t) (hy : ∀ t, 0 ≤ Y t) :
    ∑ t, Finset.univ.sup' Finset.univ_nonempty (fun i => a i * X t + b i * Y t) =
      A * ∑ t, X t + B * ∑ t, Y t - ∑ k, w k * readoutRisk X Y (u k) := by
  simp_rw [fun t => h (X t) (Y t) (hx t) (hy t)]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_comm (s := Finset.univ (α := O)) (t := Finset.univ (α := Fin n))]
  simp only [readoutRisk,Finset.mul_sum]

/-- Binary comparison on finite outcome sets with arbitrary equal row totals. -/
theorem decision_compare {X Y : O → ℝ} {P Q : I → ℝ}
    (hx : ∀ t, 0 ≤ X t) (hy : ∀ t, 0 ≤ Y t)
    (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i)
    (he : ∑ t, X t = ∑ i, P i) (hf : ∑ t, Y t = ∑ i, Q i)
    (hr : ∀ u, 0 ≤ u → readoutRisk X Y u ≤ readoutRisk P Q u) :
    ∃ K : I → O → ℝ, (∀ i t, 0 ≤ K i t) ∧ (∀ t, ∑ i, K i t = 1) ∧
      (∀ i, ∑ t, K i t * X t = P i) ∧ (∀ i, ∑ t, K i t * Y t = Q i) := by
  apply decision_sep X Y P Q
  intro a b
  obtain ⟨A,B,n,w,u,hw,hu,h⟩ := triangle_envelope a b
  have h₁ (i : I) : a i * P i + b i * Q i ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j => a j * P i + b j * Q i) :=
    Finset.le_sup' (fun j => a j * P i + b j * Q i) (Finset.mem_univ i)
  refine le_trans (Finset.sum_le_sum fun i _ => h₁ i) ?_
  rw [envelope_sum h hp hq,envelope_sum h hx hy,he,hf]
  exact sub_le_sub_left (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (hr (u k) (hu k)) (hw k)) _

end QuantumCommon
