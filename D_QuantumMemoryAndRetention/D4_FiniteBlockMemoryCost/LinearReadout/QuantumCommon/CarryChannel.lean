import QuantumCommon.MemoryFactor

/-! Restriction of a channel to two embedded spaces. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {ι ο τ β : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
  [Fintype τ] [DecidableEq τ] [Fintype β] [DecidableEq β]
  (Φ : CPTPMap ι ο) (U : Matrix ι τ ℂ) (V : Matrix ο β ℂ)
  (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
  (he : ∀ j, V * (Vᴴ * Φ.kraus j * U) = Φ.kraus j * U)

/-- Restrict the input and compress the output, retaining the original
index on every branch, including those that vanish on the input space. -/
def carry_channel (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (he : ∀ j, V * (Vᴴ * Φ.kraus j * U) = Φ.kraus j * U) : CPTPMap τ β where
  krausLen := Φ.krausLen
  kraus := fun j => Vᴴ * Φ.kraus j * U
  trace_preserving := by
    rw [← hu, ← kraus_gram Φ U]
    apply Finset.sum_congr rfl
    intro j _
    conv_rhs => rw [← he j]
    rw [Matrix.conjTranspose_mul V, Matrix.mul_assoc _ Vᴴ,
      ← Matrix.mul_assoc Vᴴ V, hv, Matrix.one_mul]

theorem carry_channel_rank (j : Fin Φ.krausLen) :
    ((carry_channel Φ U V hu hv he).kraus j).rank ≤ (Φ.kraus j).rank :=
  memory_factor_rank Vᴴ (Φ.kraus j) U

/-- A second pair of embeddings need only intertwine the same operators.
In particular there is no isometry condition on that pair. -/
theorem carry_channel_transport (W : Matrix ι τ ℂ) (W' : Matrix ο β ℂ)
    (hw : ∀ j, Φ.kraus j * W = W' * (Vᴴ * Φ.kraus j * U)) (M : Matrix τ τ ℂ) :
    W' * (carry_channel Φ U V hu hv he).apply M * W'ᴴ = Φ.apply (W * M * Wᴴ) := by
  rw [kraus_outputs, CPTPMap.apply, CPMap.apply, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [hw j]
  simp only [carry_channel, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem carry_channel_apply (M : Matrix τ τ ℂ) :
    V * (carry_channel Φ U V hu hv he).apply M * Vᴴ = Φ.apply (U * M * Uᴴ) :=
  carry_channel_transport Φ U V hu hv he U V (fun j => (he j).symm) M

/-- One common channel simultaneously gives both output identities.
Only the first pair of embeddings must be isometric. -/
theorem carry_channel_pair {k : ℕ} (U : Fin 2 → Matrix ι τ ℂ)
    (V : Fin 2 → Matrix ο β ℂ) (hu : (U 0)ᴴ * U 0 = 1) (hv : (V 0)ᴴ * V 0 = 1)
    (hr : ∀ j, (Φ.kraus j).rank ≤ k)
    (hw : ∀ i j, Φ.kraus j * U i = V i * ((V 0)ᴴ * Φ.kraus j * U 0)) :
    ∃ Ψ : CPTPMap τ β, (∀ j, (Ψ.kraus j).rank ≤ k) ∧
      ∀ i (M : Matrix τ τ ℂ), V i * Ψ.apply M * (V i)ᴴ = Φ.apply (U i * M * (U i)ᴴ) := by
  have he := fun j => (hw 0 j).symm
  exact ⟨carry_channel Φ (U 0) (V 0) hu hv he,
    fun j => (carry_channel_rank Φ (U 0) (V 0) hu hv he j).trans (hr j),
    fun i => carry_channel_transport Φ (U 0) (V 0) hu hv he (U i) (V i) (hw i)⟩

end QuantumCommon
