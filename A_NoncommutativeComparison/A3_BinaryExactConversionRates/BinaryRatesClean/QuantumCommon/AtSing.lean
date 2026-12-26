import QuantumCommon.AtEnvelope
import QuantumCommon.AtAngleSvd
import QuantumCommon.AtReturnMoment
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 2000000

variable {I D : Type} [Fintype I] [Fintype D] {M : Sq I} {v : D → ℝ} {E : D → Sq I}

theorem AtSpectrum.svd_real (h : AtSpectrum (M*Mᴴ) v E) (i : D) :
    (E i).trace = ((E i).trace.re:ℂ) := by
  have he := trace_conjTranspose (E i)
  rw [(h.herm i).eq] at he
  have hi := congrArg Complex.im he
  simp at hi
  apply Complex.ext
  · simp
  · simp; linarith

theorem AtSpectrum.svd_slice (h : AtSpectrum (M*Mᴴ) v E) :
    AtSlice M (fun i => atAngleSvd M (E i) (v i)) (fun i => (E i).trace.re)
      (fun i => sqrt (v i)) :=
  ⟨h.svd_pos,fun i => sqrt_pos.mpr (h.pos i),h.svd_partial,
    fun i => (h.svd_trace i).trans (h.svd_real i),fun i => by
      rw [Complex.ofReal_mul,h.svd_read,← h.svd_real],h.svd_expand⟩

theorem atSing_zero {n : ℕ} {t : ℝ} (_ht : 0 < t) (i : D)
    (h₁ : sqrt (v i) = t^n) (h₂ : ∀ j, sqrt (v j) ≤ sqrt (v i))
    (hp : ∀ j, 0 < v j) (r : D → ℝ) :
    (∀ j, (n:ℝ)*(-2*log t) ≤ atSingCost (sqrt (v j)) (r j) 0) ∧
      ∃ j, atSingCost (sqrt (v j)) (r j) 0 ≤ (n:ℝ)*(-2*log t)+2*log (Fintype.card D) := by
  constructor
  · intro j
    have he := log_le_log (sqrt_pos.mpr (hp j)) (h₂ j)
    rw [h₁,log_pow] at he
    rw [atSingCost,Real.rpow_zero,mul_one]
    linarith only [he]
  · have : Nonempty D := ⟨i⟩
    refine ⟨i,?_⟩
    have hk : (1:ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos (α := D)
    rw [atSingCost,Real.rpow_zero,mul_one,h₁,log_pow]
    linarith only [log_nonneg hk]

end QuantumCommon
