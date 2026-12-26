import QuantumCommon.JdGramGeometry

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

open QCert

theorem jdGram_distinct {t : ℝ} (ha : 0 ≤ t) (hb : t < 1) :
    vecProj (jdGramRays t 0) ≠ vecProj (jdGramRays t 1) := by
  intro he
  have hh := congrArg (fun M : Sq (Fin 2) => M 0 0) he
  simp [jdGramRays, vecProj_apply] at hh
  have hu : 1 = t * t := by exact_mod_cast hh
  nlinarith

theorem jdGram_rays {ρ : ℝ} (ha : 0 ≤ ρ) (hb : ρ < 1) :
    let z := jdGramRays ((1+ρ)/2)
    (∀ i, star (z i) ⬝ᵥ z i = 1) ∧
    (∀ i j, star (z i) ⬝ᵥ z j = ((if i = j then 1 else (1+ρ)/2 : ℝ) : ℂ)) ∧
    vecProj (z 0) ≠ vecProj (z 1) := by
  have hl : 0 ≤ (1+ρ)/2 := by linarith
  have hu : (1+ρ)/2 < 1 := by linarith
  exact ⟨fun i => by simp [jdGram_overlap hl hu.le], jdGram_overlap hl hu.le,
    jdGram_distinct hl hu⟩

end QuantumCommon
