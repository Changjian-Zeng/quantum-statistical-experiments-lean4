import QuantumCommon.OrbitMajorant
import QuantumCommon.OrbitIntegral

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}
variable {F : Type} [Fintype F] [DecidableEq F]
variable {E : Type} [Fintype E] [DecidableEq E]

open Real
open scoped Classical

open MeasureTheory
variable {I : Type*} [MeasurableSpace I] {μ : Measure I} {T G : Type} [Fintype T] [Fintype G]

/-- Integrability is required only for the real scores, squared errors and
acceptance functions. The label set and the measurement are fixed. -/
theorem orbit_measure (Φ : CPTPMap F E) (H : Matrix F G ℂ)
    (hH : (H * Hᴴ).trace = 1) (hk : ∀ j, (Φ.kraus j).rank ≤ k)
    (U : I → Matrix E E ℂ) (hu : ∀ i, (U i)ᴴ * U i = 1)
    (Z : I → Fin Φ.krausLen → Matrix E G ℂ)
    (hz : ∀ i j, ∃ W : Matrix F G ℂ, U i * Z i j = Φ.kraus j * W)
    {R : T → Matrix E E ℂ} {a : I → T → ℝ} {L : ℝ}
    (hr : ∀ x, (R x).PosSemidef) (hs : ∑ x, R x = 1)
    (ha : ∀ i x, 0 ≤ a i x) (hb : ∀ i x, a i x ≤ 1)
    (hL : 0 ≤ L) (hl : ∀ x, (∫ i, a i x ∂μ) ≤ L)
    (hi : ∀ x, Integrable (fun i => a i x) μ)
    (hw : Integrable (fun i => (successField R (a i) *
      (U i * Φ.apply (H * Hᴴ) * (U i)ᴴ)).trace.re) μ)
    (hd : Integrable (fun i => ∑ j, ((Φ.kraus j * H - Z i j) *
      (Φ.kraus j * H - Z i j)ᴴ).trace.re) μ)
    (ht : 15/16 ≤ ∫ i, (successField R (a i) * (U i * Φ.apply (H * Hᴴ) * (U i)ᴴ)).trace.re ∂μ)
    (he : (∫ i, ∑ j, ((Φ.kraus j * H - Z i j) *
      (Φ.kraus j * H - Z i j)ᴴ).trace.re ∂μ) ≤ 1/16) :
    (Real.sqrt (15/16) - 1/4)^2 ≤ L * (k:ℝ) ∧ 1/2 < L * (k:ℝ) := by
  obtain ⟨b,hb',hk',h⟩ := orbit_majorant Φ H hH hk U hu Z hz hr hs
  exact orbit_integral hb' hk' hw hd hi hL hl ht he (fun i => h i (a i) (ha i) (hb i))

end QuantumCommon
