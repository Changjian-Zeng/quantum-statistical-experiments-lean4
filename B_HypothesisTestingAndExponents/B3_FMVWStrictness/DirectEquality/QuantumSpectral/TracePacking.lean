import QuantumSpectral.ThickBall
import QuantumSpectral.Packing
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A slice of constant complex trace has two fewer real dimensions.
Removing its common scalar part preserves distances and does not increase
the radius of the containing Frobenius ball. -/
namespace QuantumSpectral
open Matrix Module
open scoped Matrix.Norms.Frobenius

private theorem rank_slice (m : ℕ) :
    finrank ℝ (traceLinearMap (Fin m) ℝ ℂ).ker = 2*m^2-2 := by
  have rank := (traceLinearMap (Fin m) ℝ ℂ).finrank_range_add_finrank_ker
  have dim : finrank ℝ ℂ = 2 := by rw [finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
  rw [finrank_matrix, Fintype.card_fin, dim, mul_comm _ 2, ← pow_two] at rank
  by_cases hm : m = 0
  · subst m
    have z : 2 * (0 : ℕ)^2 = 0 := by norm_num
    rw [z] at rank
    rw [z, Nat.zero_sub]
    exact (Nat.add_eq_zero_iff.mp rank).2
  · let _ : NeZero m := ⟨hm⟩
    have surj : Function.Surjective (traceLinearMap (Fin m) ℝ ℂ) := Matrix.trace_surjective
    rw [LinearMap.range_eq_top.mpr surj, finrank_top, dim] at rank
    omega

private theorem scalar_center {m : ℕ} (X : Space m) :
    ∃ c : ℂ, (c • (1 : Space m)).trace = X.trace := by
  by_cases hm : m = 0
  · subst m
    exact ⟨0, by simp [Matrix.trace]⟩
  · refine ⟨X.trace / (m : ℂ), ?_⟩
    rw [trace_smul, smul_eq_mul, trace_one, Fintype.card_fin, div_mul_cancel₀]
    exact Nat.cast_ne_zero.mpr hm

private theorem center_bound {m : ℕ} (X : Space m) (c : ℂ)
    (e : X.trace = (c • (1 : Space m)).trace) : ‖X - c • (1 : Space m)‖ ≤ ‖X‖ := by
  let Z := X - c • (1 : Space m)
  have zero : Z.trace = 0 := by unfold Z; rw [trace_sub, e, sub_self]
  have pyth : ‖Z + c • (1 : Space m)‖^2 = ‖Z‖^2 + ‖c • (1 : Space m)‖^2 := by
    rw [← frobenius_square, ← frobenius_square, ← frobenius_square]
    simp [sq, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, trace_add, trace_smul, trace_conjTranspose, zero]
  have add : Z + c • (1 : Space m) = X := sub_add_cancel _ _
  rw [add] at pyth
  change ‖Z‖ ≤ ‖X‖
  nlinarith only [pyth, sq_nonneg ‖c • (1 : Space m)‖, norm_nonneg X]

theorem trace_pack_centered {m k : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (x : Fin (k+1) → Space m) (hx : ∀ i, ‖x i‖ ≤ R)
    (hs : ∀ i j, i ≠ j → r < ‖x i - x j‖) (ht : ∀ i, (x i).trace = (x 0).trace) :
    ((k+1 : ℕ) : ℝ) ≤ (1+2*R/r)^(2*m^2-2) := by
  obtain ⟨c, hc⟩ := scalar_center (x 0)
  let z (i : Fin (k+1)) : (traceLinearMap (Fin m) ℝ ℂ).ker :=
    ⟨x i - c • (1 : Space m), by
      rw [LinearMap.mem_ker, traceLinearMap_apply, trace_sub, ht i, hc, sub_self]⟩
  have bound (i) : ‖z i‖ ≤ R := (center_bound (x i) c ((ht i).trans hc.symm)).trans (hx i)
  have sep (i j) (h : i ≠ j) : r < ‖z i - z j‖ := by
    change r < ‖(x i - c • (1 : Space m)) - (x j - c • (1 : Space m))‖
    rw [sub_sub_sub_cancel_right]
    exact hs i j h
  rw [← rank_slice]
  exact packing_estimate hR hr z bound sep

theorem trace_pack {m k : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (x : Fin (k+1) → Space m) (hx : ∀ i, ‖x i‖ ≤ R)
    (hs : ∀ i j, i ≠ j → r < ‖x i - x j‖) (ht : ∀ i, (x i).trace = (x 0).trace) :
    ((k+1 : ℕ) : ℝ) ≤ (1+4*R/r)^(2*m^2-2) := by
  apply (trace_pack_centered hR hr x hx hs ht).trans
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) hr.le)) _

end QuantumSpectral
