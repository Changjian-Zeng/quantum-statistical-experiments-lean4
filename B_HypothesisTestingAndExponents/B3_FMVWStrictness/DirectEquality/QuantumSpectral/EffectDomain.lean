import QuantumSpectral.Pieces
import QuantumSpectral.TraceSum
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Binary effects form a compact convex order interval. -/
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

private theorem effect_interval (m : ℕ) :
    {T : Mat (Fin m) | Eff T} = Set.Icc 0 1 := by
  ext T
  simp only [Set.mem_ofPred_eq, Eff, Set.mem_Icc, ← Matrix.nonneg_iff_posSemidef, sub_nonneg]

theorem effect_nonempty (m : ℕ) : {T : Mat (Fin m) | Eff T}.Nonempty :=
  ⟨0, PosSemidef.zero, by rw [sub_zero]; exact PosSemidef.one⟩

theorem effect_convex (m : ℕ) : Convex ℝ {T : Mat (Fin m) | Eff T} := by
  rw [effect_interval]
  exact convex_Icc _ _

open scoped Matrix.Norms.L2Operator in
private theorem order_compact (m : ℕ) : IsCompact (Set.Icc (0 : Mat (Fin m)) 1) := by
  apply (isCompact_closedBall (0 : Mat (Fin m)) 1).of_isClosed_subset isClosed_Icc
  intro T h
  rw [Metric.mem_closedBall, dist_zero_right]
  simpa only [Nat.cast_one] using
    (CStarAlgebra.norm_le_natCast_iff_of_nonneg T 1 h.1).mpr (by simpa only [Nat.cast_one] using h.2)

theorem effect_compact (m : ℕ) : IsCompact {T : Mat (Fin m) | Eff T} := by
  rw [effect_interval]
  exact order_compact m

private theorem residual {m : ℕ} {T : Mat (Fin m)} (ht : Eff T) :
    (T - T*T).PosSemidef := by
  have eq : T - T*T = (1-T)ᴴ * T * (1-T) + Tᴴ * (1-T) * T := by
    rw [ht.1.isHermitian.eq, ht.2.isHermitian.eq]
    noncomm_ring
  rw [eq]
  exact (ht.1.conjTranspose_mul_mul_same _).add (ht.2.conjTranspose_mul_mul_same _)

private theorem trace_bound {m : ℕ} {T H : Mat (Fin m)} (ht : Eff T) (hh : H.PosSemidef) :
    (T * H * T).trace.re ≤ (H * T).trace.re := by
  have h := trace_pair hh (residual ht)
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at h
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
  exact sub_nonneg.mp h

theorem effect_energy {m : ℕ} {T H G : Mat (Fin m)}
    (ht : Eff T) (hh : H.PosSemidef) (hg : G.PosSemidef) :
    ((1-T)ᴴ * H * (1-T)).trace.re + (T * G * Tᴴ).trace.re ≤ risk H G T := by
  have hc : Eff (1-T) := ⟨ht.2, by rw [sub_sub_cancel]; exact ht.1⟩
  rw [ht.2.isHermitian.eq, ht.1.isHermitian.eq]
  exact add_le_add (trace_bound hc hh) (trace_bound ht hg)

end QuantumSpectral
