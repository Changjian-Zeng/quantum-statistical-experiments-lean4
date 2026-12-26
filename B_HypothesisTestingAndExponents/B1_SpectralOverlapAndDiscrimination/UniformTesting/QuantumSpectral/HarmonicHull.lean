import QuantumSpectral.HarmonicPrior
import QuantumSpectral.UniformSupport
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality

theorem harmonic_hull {K I : Type} [Fintype I] [Nonempty I]
    {A : K → Space m} {B : I → Space m} {C : Space m}
    (ha : ∀ i, (A i).PosDef) (hb : ∀ i, (B i).PosDef) (hc : C.PosSemidef)
    {t : ℝ} (ht : 0 < t)
    (h : TrialMax A C)
    (hull : ∀ x, ∃ w : I → ℝ, Prior w ∧ ∑ i, w i • (B i)⁻¹ ≤ (t • A x)⁻¹) :
    FixedDom B (t • C) := by
  have hp := fun i => (hb i).posSemidef
  apply (tensor_dominance hp (hc.smul ht.le)).1.mp
  intro n f hf
  obtain ⟨z,hz⟩ := h n f hf
  obtain ⟨w,hw,inverse⟩ := hull z
  have pos := (ha z).smul ht
  have d := harmonic_prior hb pos hw inverse n
  have e := (mixed_iff_trials hp pos.posSemidef hw.1).mp d f hf
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => f (B i)) Finset.univ_nonempty
  refine ⟨i,?_⟩
  calc
    f (t • C) = t^n * f C := hf.scaling hc ht.le
    _ ≤ t^n * f (A z) := mul_le_mul_of_nonneg_left hz (pow_nonneg ht.le _)
    _ = f (t • A z) := (hf.scaling (ha z).posSemidef ht.le).symm
    _ ≤ _ := e
    _ ≤ ∑ j, w j * f (B i) :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (hw.1 j)
    _ = _ := by rw [← Finset.sum_mul,hw.2,one_mul]

end QuantumSpectral