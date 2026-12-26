import QuantumCommon.AtReturnPack
import QuantumCommon.BinStartPower
import QuantumCommon.JdGramPairInput

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000

theorem atReturn_ray {H : Type} [Fintype H] (z : Fin 2 → H → ℂ) {t : ℝ}
    (hz : ∀ i, star (z i) ⬝ᵥ z i = 1) (ht : star (z 0) ⬝ᵥ z 1 = (t:ℂ)) (m : ℕ) :
    (∀ i, star (wordVec (z i) m) ⬝ᵥ wordVec (z i) m = 1) ∧
    star (wordVec (z 0) m) ⬝ᵥ wordVec (z 1) m = ((t^m:ℝ):ℂ) ∧
    fcBlock (fun i => vecProj (z i)) m = (fun i => vecProj (wordVec (z i) m)) := by
  refine ⟨fun i => ?_,?_,funext (fun i => binStart_word (z i) m)⟩
  · rw [wordVec_dot,hz,one_pow]
  · rw [wordVec_dot,ht,Complex.ofReal_pow]

theorem atReturn_rays {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (m : ℕ) :
    let z := jdGramRays t
    (∀ i, star (wordVec (z i) m) ⬝ᵥ wordVec (z i) m = 1) ∧
    star (wordVec (z 0) m) ⬝ᵥ wordVec (z 1) m = ((t^m:ℝ):ℂ) ∧
    fcBlock (fun i => vecProj (z i)) m = (fun i => vecProj (wordVec (z i) m)) := by
  exact atReturn_ray (jdGramRays t) (fun i => by simp [jdGram_overlap ht hu])
    (jdGram_overlap ht hu 0 1) m

end QuantumCommon
