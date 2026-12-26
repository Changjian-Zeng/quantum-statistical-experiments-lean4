import QuantumSpectral.PositiveHull
import QuantumSpectral.ThickBall
import QuantumSpectral.OrbitTest

/-! All square factors of a compact family of states. -/
namespace QuantumSpectral.Positive

open Matrix
open scoped Matrix.Norms.Frobenius
variable {m : ℕ} {S : Set (Space m)}

def gramSources (S : Set (Space m)) : Set (Space m) := {X | X * Xᴴ ∈ S}

theorem gram_compact (hs : StateFamily S) (cs : IsCompact S) : IsCompact (gramSources S) := by
  have cont : Continuous (fun X : Space m => X * Xᴴ) :=
    continuous_id.mul continuous_id.matrix_conjTranspose
  apply (isCompact_closedBall (0 : Space m) 1).of_isClosed_subset (cs.isClosed.preimage cont)
  intro X hx
  have tr : (X * Xᴴ).trace = 1 := (hs.2 _ hx).2
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _),
    ← frobenius_square, sq, Matrix.trace_mul_comm, tr, Complex.one_re]

theorem gram_nonempty (hs : StateFamily S) : (gramSources S).Nonempty := by
  obtain ⟨A,hA⟩ := hs.1
  obtain ⟨X,rfl⟩ := gram_root (hs.2 A hA).1
  exact ⟨X,hA⟩

end QuantumSpectral.Positive
