import QuantumCommon.Joint
import QuantumCommon.Decode
import QuantumCommon.Factor

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι α ο τ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype ο] [DecidableEq ο]

/-- An instrument with a free finite outcome t and a k-dimensional quantum
output. Only t is sent to the decoder, never the inner Kraus index s. -/
def ViaMemory (k : ℕ) (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) : Prop :=
  ∃ (r : ℕ) (l : Fin r → ℕ) (V : (t : Fin r) → Fin (l t) → Matrix (Fin k) ι ℂ)
    (D : Fin r → CPTPMap (Fin k) ο),
    (∑ t, ∑ s, (V t s)ᴴ * V t s) = 1 ∧
    ∀ i, (∑ t, (D t).apply (∑ s, V t s * X i * (V t s)ᴴ)) = Y i

/-- A single decomposition works for all inputs, even off the specified family. -/
theorem encode_channel [Nonempty ο] (k : ℕ) (Φ : CPTPMap ι ο)
    (hk : ∀ t, (Φ.kraus t).rank ≤ k) :
    ∃ (V : Fin Φ.krausLen → Matrix (Fin k) ι ℂ)
      (D : Fin Φ.krausLen → CPTPMap (Fin k) ο),
      (∑ t, (V t)ᴴ * V t) = 1 ∧
      ∀ X, (∑ t, (D t).apply (V t * X * (V t)ᴴ)) = Φ.apply X := by
  choose V D hV hD using fun t => factor_rank (Φ.kraus t) k (hk t)
  refine ⟨V,D,?_,fun X => ?_⟩
  · simpa only [hV] using Φ.trace_preserving
  · exact Finset.sum_congr rfl (fun t _ => hD t X)

/-- The operational memory cost is the smallest possible maximal single Kraus rank. -/
theorem memory_rank_iff [Nonempty ο] (k : ℕ) (X : τ → Matrix ι ι ℂ)
    (Y : τ → Matrix ο ο ℂ) : ViaMemory k X Y ↔ RankExact k X Y := by
  constructor
  · rintro ⟨r,l,V,D,hs,h⟩
    obtain ⟨Φ,hk,ha⟩ := merge_instrument k r l V D hs
    exact ⟨Φ,hk,fun i => (ha _).trans (h i)⟩
  · rintro ⟨Φ,hk,h⟩
    obtain ⟨V,D,hv,hd⟩ := encode_channel k Φ hk
    refine ⟨Φ.krausLen,fun _ => 1,fun t _ => V t,D,?_,fun i => ?_⟩
    · simpa using hv
    · simpa using (hd (X i)).trans (h i)

/-- One finite matrix criterion for memory-constrained conversion. -/
theorem memory_gram_iff [Nonempty ο] [Fintype τ] (k : ℕ) (hk : 1 ≤ k)
    (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) (hx : ∀ i, (X i).PosSemidef) :
    ViaMemory k X Y ↔ StateGram k X Y :=
  (memory_rank_iff k X Y).trans (state_gram_iff k hk X Y hx)

theorem memory_mono [Nonempty ο] {k l : ℕ} (hkl : k ≤ l) {X : τ → Matrix ι ι ℂ}
    {Y : τ → Matrix ο ο ℂ} (h : ViaMemory k X Y) : ViaMemory l X Y := by
  rw [memory_rank_iff] at h ⊢
  obtain ⟨Φ,hk,h⟩ := h
  exact ⟨Φ,fun t => (hk t).trans hkl,h⟩

end QuantumCommon
