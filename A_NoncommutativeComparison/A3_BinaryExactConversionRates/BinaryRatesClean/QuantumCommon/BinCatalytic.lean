import QuantumCommon.BinRoute

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 2100000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K N : ℕ} {c : ℝ}

/-- A finite positive table implements a physical two-row catalytic
conversion when the common columns describe the second states. -/
theorem binCatalytic {x : I → ℝ} {y : G → ℝ}
    {J : Matrix I Unit ℂ} {V : Matrix G Unit ℂ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (tx : ∑ i, x i = 1) (ty : ∑ i, y i = 1)
    (hJ : Jᴴ * J = 1) (hV : Vᴴ * V = 1)
    {a : I → ℕ} {b : G → ℕ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ i, a i ≤ K) (hb : ∀ i, b i ≤ K)
    (hx₀ : ∀ i, 2^a i * r ≤ (x i)⁻¹) (hy₀ : ∀ i, (y i)⁻¹ ≤ 2^b i * r)
    (hi : BinInterval (binEffects J) (binEffects V) a b)
    (hN : 3*K*(K-1)*(K-2) ≤ N+2) :
    Exact (fun i : Fin 2 => ![realDiag x,J*Jᴴ] i ⊗ₖ binPair N i)
      (fun i => ![realDiag y,V*Vᴴ] i ⊗ₖ binPair N i) := by
  have hs : IsQuantumState (realDiag x) := by
    refine ⟨(realDiag_pos hx).posSemidef, ?_⟩
    rw [realDiag, trace_diagonal, ← Complex.ofReal_sum, tx, Complex.ofReal_one]
  have ht : IsQuantumState (realDiag y) := by
    refine ⟨(realDiag_pos hy).posSemidef, ?_⟩
    rw [realDiag, trace_diagonal, ← Complex.ofReal_sum, ty, Complex.ofReal_one]
  have hs' := binChannel_product_state N hs
  have ht' := binChannel_product_state N ht
  have hj := (binLift_gram N J).trans hJ
  have hv := (binLift_gram N V).trans hV
  obtain ⟨T,e,hc,hd⟩ := (binInterpolation (V := binLift N V) hs'.1 ht'.1 hj).mp
    (fun t h => (binTensor_test hJ hV hx hy hr ha hb hx₀ hy₀ hi (binSlope_fine K N hN) t h).posSemidef)
  obtain ⟨Φ,hΦ,hb'⟩ := binChannel_complete hs' ht' (c := 1) le_rfl hj hv e hc
    (by simpa only [Complex.ofReal_one,one_smul] using hd)
  simp only [Complex.ofReal_one,one_smul] at hb'
  have he := binFlag_equal ⟨Φ.apply_posSemidef hs'.1,(Φ.apply_trace _).trans hs'.2⟩ ht' hb'
  refine ⟨Φ,fun i => ?_⟩
  fin_cases i
  · exact he
  · have hf := hΦ 1
    rw [binChannel_lift_apply,binChannel_lift_apply,Matrix.mul_one,Matrix.mul_one] at hf
    exact hf

end QuantumCommon
