import QuantumSpectral.StrongPureSample
import QuantumSpectral.StrongEquatorApprox
import QuantumSpectral.StrongEquatorGrid

namespace QuantumSpectral
open Matrix Set
open scoped ComplexOrder MatrixOrder

theorem pure_equator : PureFamily equator := by
  rintro Y ⟨z,rfl⟩
  let t := Real.sqrt (2:ℝ)⁻¹
  have h : (t:ℂ)*t = (Complex.ofReal ((2:ℝ)⁻¹)) := by
    rw [← Complex.ofReal_mul,show t*t = (2:ℝ)⁻¹ from Real.mul_self_sqrt (by norm_num)]
  let w : Fin 2 → ℂ := ![1,(z:ℂ)]
  refine ⟨fun i => (t:ℂ) * w i,?_⟩
  ext i j
  change (2:ℝ)⁻¹ • (w i * star (w j)) = ((t:ℂ)*w i)*star ((t:ℂ)*w j)
  rw [Complex.real_smul,star_mul,Complex.star_def,Complex.conj_ofReal,
    ← h]
  ring

/-- Smallest worst-case cardinality with an arbitrary finite factor.
The sample is fixed before the positive test and its bound are chosen. -/
theorem sharp_pure_size (n : ℕ) :
    IsLeast {k : ℕ | ∀ T : Set (Space 2), StateFamily T → PureFamily T →
      ∃ F : Set (Space 2), ∃ d : ℕ, TestSample T F n d ∧ F.ncard ≤ k} (n+1) := by
  constructor
  · intro T ht hp
    obtain ⟨F,hf,b⟩ := pure_sample ht hp n
    exact ⟨F,_,hf,b⟩
  · intro k hk
    obtain ⟨F,d,hf,b⟩ := hk equator equator_family pure_equator
    exact (equator_sample_min hf).trans b

theorem sharp_compact_pure_size (n : ℕ) :
    IsLeast {k : ℕ | ∀ T : Set (Space 2), StateFamily T → PureFamily T → IsCompact T →
      ∃ F : Set (Space 2), TestSample T F n ((n+1)^2) ∧ F.ncard ≤ k} (n+1) := by
  constructor
  · exact fun _ ht hp hc => compact_pure_sample ht hp hc n
  · intro k hk
    obtain ⟨F,hf,b⟩ := hk equator equator_family pure_equator equator_compact
    exact (equator_sample_min hf).trans b

theorem sharp_pure_success (n : ℕ) :
    IsLeast {k : ℕ | ∀ T : Set (Space 2), StateFamily T → PureFamily T →
      ∃ F : Set (Space 2), F ⊆ T ∧ F.Finite ∧ F.Nonempty ∧ F.ncard ≤ k ∧
        ∃ C : ℝ, 0 < C ∧ ∀ S, StateFamily S → ∀ r : ℝ,
          bestSuccess S F n r ≤ C * bestSuccess S T n r} (n+1) := by
  constructor
  · intro T ht hp
    obtain ⟨F,hf,b⟩ := pure_sample ht hp n
    have h : 0 < 4*(n+1)^2 := by positivity
    exact ⟨F,hf.1,hf.2.2.1,hf.2.1,b,_,Nat.cast_pos.mpr h,fun _ hs => hf.best hs ht h⟩
  · intro k hk
    obtain ⟨F,sub,fin,ne,b,C,hC,h⟩ := hk equator equator_family pure_equator
    exact (equator_approx_min sub fin ne hC (h _ phase_center_family)).trans b

end QuantumSpectral
