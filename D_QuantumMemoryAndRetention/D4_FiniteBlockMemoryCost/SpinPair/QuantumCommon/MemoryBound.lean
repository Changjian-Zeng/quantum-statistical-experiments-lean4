import QuantumCommon.MemoryShift
import QuantumCommon.MemoryChain
import QuantumCommon.MemoryFactor
import QuantumCommon.Memory
import CatalystCenterPetz.FixedPointCommutant

namespace QuantumCommon
open Matrix
open scoped ComplexOrder
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
    {H E : Matrix ι ι ℂ} {δ : ℂ} {n k d : ℕ}

/-- No normality or self-adjointness assumption on H is needed.
Only the raising operator has to commute with the branches. -/
theorem shift_rank_witness (L : τ → Matrix ι ι ℂ)
    (hu : ∑ t, L t * (L t)ᴴ = 1)
    (hd : δ ≠ 0) (hc : H * E - E * H = δ • E)
    (he : ∀ t, E * L t = L t * E) (hn : E^n ≠ 0) :
    ∃ t, n+1 ≤ (L t).rank := by
  obtain ⟨t,ht⟩ := unital_hit L hu hn
  exact ⟨t,nilpotent_rank_chain (shift_nilpotent hd hc) (he t) ht⟩

/-- An arbitrary two-sided restriction or change of coordinates is allowed. -/
theorem compressed_rank_witness {α β : Type} [Fintype α] [Fintype β]
    (K : τ → Matrix α β ℂ) (A : Matrix ι α ℂ) (B : Matrix β ι ℂ)
    (hu : ∑ t, (A * K t * B) * (A * K t * B)ᴴ = 1)
    (hd : δ ≠ 0) (hc : H * E - E * H = δ • E)
    (he : ∀ t, E * (A * K t * B) = (A * K t * B) * E) (hn : E^n ≠ 0) :
    ∃ t, n+1 ≤ (K t).rank := by
  obtain ⟨t,ht⟩ := shift_rank_witness (fun j => A * K j * B) hu hd hc he hn
  exact ⟨t,ht.trans (memory_factor_rank A (K t) B)⟩

open CatalystCenterPetz

theorem dual_shift_rank (U : CPTPMap d d) {P H E : Matrix (Fin d) (Fin d) ℂ}
    (hp : IsPD P) (hf : U.apply P = P) (he : U.dualApply E = E)
    (hd : δ ≠ 0) (hc : H * E - E * H = δ • E) (hn : E^n ≠ 0) :
    ∃ t, n+1 ≤ (U.K t).rank := by
  let L := fun t => (U.K t)ᴴ
  have hu : ∑ t, L t * (L t)ᴴ = 1 := by simpa [L] using U.trace_preserving
  have he' : U.dualApply Eᴴ = Eᴴ := (heisenberg_fixed_mul_and_star U hp hf he he).2
  have hm : ∀ t, E * L t = L t * E := by
    intro t
    have ht := (heisenberg_fixed_iff_commutes_with_kraus U hp hf Eᴴ).mp he' t
    simpa only [L,conjTranspose_mul,conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose ht.symm
  obtain ⟨t,ht⟩ := shift_rank_witness L hu hd hc hm hn
  exact ⟨t,ht.trans_eq (Matrix.rank_conjTranspose (U.K t))⟩

/-- A conditional memory bound. It remains to construct the indicated
operators for every channel preserving the particular input family. -/
theorem memory_of_dual_shift {σ : Type} [NeZero d]
    (X : σ → Matrix (Fin d) (Fin d) ℂ)
    (cert : ∀ U : CPTPMap d d, (∀ i, U.apply (X i) = X i) →
      ∃ P H E : Matrix (Fin d) (Fin d) ℂ, ∃ c : ℂ,
        IsPD P ∧ U.apply P = P ∧ U.dualApply E = E ∧ c ≠ 0 ∧ H * E - E * H = c • E ∧ E^n ≠ 0)
    (hv : ViaMemory k X X) : n+1 ≤ k := by
  obtain ⟨Φ,hr,hΦ⟩ := (memory_rank_iff _ _ _).mp hv
  let U : CPTPMap d d := ⟨Φ.krausLen,Φ.kraus,Φ.trace_preserving⟩
  obtain ⟨P,H,E,c,hp,hf,he,hd,hc,hn⟩ := cert U hΦ
  obtain ⟨t,ht⟩ := dual_shift_rank U hp hf he hd hc hn
  exact ht.trans (hr t)

end QuantumCommon
