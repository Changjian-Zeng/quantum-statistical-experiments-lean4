import QuantumCommon.PulseRecoverMap
import QuantumCommon.PulseRecoverTest

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (G : StarSubalgebra ℂ (Matrix ι ι ℂ × Matrix κ κ ℂ))
  {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}

variable {T : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}

theorem pulse_recover_star (hσ : σ.PosDef)
    (hs : ∀ V ∈ G, σ * V.2 = V.2 * σ)
    (hm : ∀ X, ∃ V ∈ G, V.2 = T X)
    (ht : ∀ X, ∀ V ∈ G, trace (T X * V.2 * σ) = trace (X * V.1)) (X : Matrix ι ι ℂ) :
    (T X)ᴴ = T Xᴴ := by
  obtain ⟨U,hu,hu'⟩ := hm X
  obtain ⟨W,hw,hw'⟩ := hm Xᴴ
  rw [← hu',← hw']
  apply pulse_recover_unique G hσ (G.star_mem' hu) hw
  intro V hv
  change trace (U.2ᴴ * V.2 * σ) = trace (W.2 * V.2 * σ)
  rw [hu',hw',ht _ _ hv]
  have h := congrArg star (ht X (star V) (G.star_mem' hv))
  change star (trace (T X * V.2ᴴ * σ)) = star (trace (X * V.1ᴴ)) at h
  rw [← trace_conjTranspose, ← trace_conjTranspose, conjTranspose_mul,
    conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    conjTranspose_conjTranspose,hσ.isHermitian.eq,← Matrix.mul_assoc,hs _ hv,
    trace_mul_comm _ (T X)ᴴ,← Matrix.mul_assoc,trace_mul_comm V.1] at h
  exact h

theorem pulse_recover_hermitian (hσ : σ.PosDef)
    (hs : ∀ V ∈ G, σ * V.2 = V.2 * σ)
    (hm : ∀ X, ∃ V ∈ G, V.2 = T X)
    (ht : ∀ X, ∀ V ∈ G, trace (T X * V.2 * σ) = trace (X * V.1)) :
    (choiOnPairs T).IsHermitian := by
  apply pulse_block_ext
  intro i j
  rw [pulse_block_star]
  change (T (single j i 1))ᴴ = T (single i j 1)
  rw [pulse_recover_star G hσ hs hm ht,conjTranspose_single,star_one]

end QuantumCommon
