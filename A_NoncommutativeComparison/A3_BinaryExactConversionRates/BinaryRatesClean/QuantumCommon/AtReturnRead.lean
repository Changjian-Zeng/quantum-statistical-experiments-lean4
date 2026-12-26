import QuantumCommon.AtReturnPure
import QuantumCommon.AtRead

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000

variable {I : Type} [Fintype I] {Z : Fin 2 → Sq I} {t : ℝ}

/-- One tag for every positive word length. The two row masses are both one. -/
theorem atReturn_read (x : Fin 2 → I → ℂ) (hZ : ∀ i, Z i = vecProj (x i))
    (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) (ht : 0 < t)
    (he : ‖star (x 0) ⬝ᵥ x 1‖ = t) :
    AtRead Z (fun _ _ => -2*log t) := by
  intro n hn
  refine ⟨Unit,inferInstance,inferInstance,fcBlock Z n,
    fun i _ => fcBlock Z n i,fun _ => fcBlock Z n 0,
    fun _ _ => 1,fun _ => t^n,atReturn_pureBlock x hZ hx ht he n,?_,?_⟩
  · rw [Fintype.card_unit]
    exact Nat.succ_le_of_lt (by positivity)
  · have htr : (fcBlock Z n 0).trace = 1 := by
      rw [fcBlock,hZ,binStart_word,vecProj,trace_vecMulVec,dotProduct_comm,wordVec_dot,hx,one_pow]
    intro u v _ _
    have hs : atScore ((fcBlock Z n 0).trace.re*1) ((fcBlock Z n 0).trace.re*1) (t^n) u v =
        (n:ℝ)*(-2*log t) := by
      simp only [atScore,htr,Complex.one_re,one_mul,log_one,mul_zero,sub_zero,log_pow]
      ring
    refine ⟨fun _ => hs.ge,(),?_⟩
    simpa only [Fintype.card_unit,Nat.cast_one,log_one,mul_zero,add_zero] using hs.le

theorem atReturn_read_rays {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    AtRead (fun i => vecProj (jdGramRays t i)) (fun _ _ => -2*log t) := by
  refine atReturn_read (jdGramRays t) (fun _ => rfl)
    (fun i => by simp [jdGram_overlap ht.le hu]) ht ?_
  rw [jdGram_overlap ht.le hu,ite_eq_right (by decide),Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ht]

end QuantumCommon
