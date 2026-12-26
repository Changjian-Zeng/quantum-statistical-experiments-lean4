import QuantumCommon.WaveBasic
import QuantumCommon.PrefixProject
import QuantumCommon.OrbitRange

/-! A simultaneous estimate for all vectors in the range of one operator. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F G T : Type} [Fintype F] [Fintype G] [Fintype T]
    [DecidableEq F] [DecidableEq G] {k : ℕ}

theorem wave_range (K : Matrix F G ℂ) (hk : K.rank ≤ k) (P : T → Matrix F F ℂ)
    (hp : ∀ q, (P q).IsHermitian) (hi : ∀ q, P q * P q = P q)
    (hs : ∑ q, P q ≤ 1) :
    ∃ w : T → ℝ, (∀ q, 0 ≤ w q) ∧ (∑ q, w q) ≤ (k : ℝ) ∧
      ∀ q (u : G → ℂ), waveNorm (P q *ᵥ (K *ᵥ u))^2 ≤ w q * waveNorm (K *ᵥ u)^2 := by
  obtain ⟨E,he,hiE,hK,hr⟩ := orbit_range K
  have hE : E.PosSemidef := by
    simpa only [he.eq, hiE] using Matrix.posSemidef_conjTranspose_mul_self E
  have hP (q : T) : (P q).PosSemidef := by
    simpa only [(hp q).eq, hi q] using Matrix.posSemidef_conjTranspose_mul_self (P q)
  refine ⟨fun q => (P q * E).trace.re, fun q =>
    (Complex.le_def.mp (positive_trace_product (hP q) hE).1).1, ?_, ?_⟩
  · have h := (Complex.le_def.mp (positive_trace_product
      (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hs)) hE).1).1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sum_mul, trace_sub, trace_sum, Complex.sub_re,
      Complex.re_sum, Complex.zero_re, orbit_trace_rank he hiE] at h
    exact (sub_nonneg.mp h).trans (by exact_mod_cast hr.trans hk)
  · intro q u
    have hv : E *ᵥ (K *ᵥ u) = K *ᵥ u := by rw [Matrix.mulVec_mulVec, hK]
    rw [waveNorm_inner, ← prefix_move (hp q), Matrix.mulVec_mulVec, hi q,
      waveNorm_sq, mul_comm]
    exact prefix_cap he hiE (hP q) _ hv

end QuantumCommon
