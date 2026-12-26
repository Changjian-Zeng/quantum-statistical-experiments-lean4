import QuantumCommon.IndexEntireFrameProduct
import QuantumCommon.Operational

/-! An obstruction to exact simultaneous transposition at equal block lengths. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1000000

variable {I τ : Type} [Fintype I] [DecidableEq I] {X : τ → Sq I}

omit [Fintype I] in
private theorem index_scalar_power (c : ℂ) (n : ℕ) :
    tensorPowerMat (c • (1 : Sq I)) n = c ^ n • (1 : Sq (Fin n → I)) := by
  rw [← tensorPowerMat_one]
  ext x y
  simp only [tensorPowerMat_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The scalar reference makes the channel unital. Two Hermitian rows with
preserved quadratic traces then test the orientation of every third row. -/
theorem index_power_reverse_trace (u i j k : τ) {c : ℂ} (hc : c ≠ 0)
    (hu : X u = c • (1 : Sq I)) (hi : (X i).IsHermitian) (hj : (X j).IsHermitian)
    {n : ℕ} (h : plainBlocks X (fun t => (X t)ᵀ) n n) :
    (X i * X j * X k).trace ^ n = (X k * X j * X i).trace ^ n := by
  obtain ⟨T,hT⟩ := h
  have he (t : τ) : T.apply (tensorPowerMat (X t) n) = (tensorPowerMat (X t) n)ᵀ := hT t
  have h1 : T.apply 1 = 1 := by
    have e := he u
    rw [hu, index_scalar_power, T.apply_smul, transpose_smul, transpose_one] at e
    exact smul_right_injective _ (pow_ne_zero n hc) e
  have e := index_unit_reverse_trace h1 (tensorPowerMat_isHermitian hi n)
    (tensorPowerMat_isHermitian hj n) (he i) (he j) (he k)
  simpa only [tensorPowerMat_mul, tensorPowerMat_trace] using e

theorem index_power_transpose_obstruction (u i j k : τ) {c : ℂ} (hc : c ≠ 0)
    (hu : X u = c • (1 : Sq I)) (hi : (X i).IsHermitian) (hj : (X j).IsHermitian)
    {n : ℕ} (hne : (X i * X j * X k).trace ^ n ≠ (X k * X j * X i).trace ^ n) :
    ¬ plainBlocks X (fun t => (X t)ᵀ) n n ∧ ¬ plainBlocks (fun t => (X t)ᵀ) X n n := by
  refine ⟨fun h => hne (index_power_reverse_trace u i j k hc hu hi hj h), fun h => ?_⟩
  have hu' : (X u)ᵀ = c • (1 : Sq I) := by rw [hu, transpose_smul, transpose_one]
  have h' : plainBlocks (fun t => (X t)ᵀ) (fun t => (X t)ᵀᵀ) n n := by
    simpa only [transpose_transpose] using h
  have e := index_power_reverse_trace (X := fun t => (X t)ᵀ)
    u i j k hc hu' hi.transpose hj.transpose h'
  apply hne
  simpa only [← transpose_mul, trace_transpose, Matrix.mul_assoc] using e.symm

end QuantumCommon
