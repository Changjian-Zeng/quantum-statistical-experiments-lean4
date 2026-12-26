import AcceptedEffect
noncomputable section
namespace LieMemory
open Matrix Module BlockDiagMemory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ο : Type} [Fintype ο] [DecidableEq ο] {k : ℕ}

theorem positive_pair {A N : Matrix ο ο ℂ} (ha : 0 ≤ A) (hn : 0 ≤ N) :
    0 ≤ (A * N).trace.re := by
  let S := CFC.sqrt N
  have e : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg N)).isHermitian.eq
  have z : S*S = N := CFC.sqrt_mul_sqrt_self _ hn
  have h := (Matrix.nonneg_iff_posSemidef.mp ha).mul_mul_conjTranspose_same S
  have t := posSemidef_trace_re_nonneg h
  rw [e,trace_mul_cycle, z] at t
  rw [trace_mul_comm]
  exact t

theorem pair_mono {A B N : Matrix ο ο ℂ} (h : A ≤ B) (hn : 0 ≤ N) :
    (A * N).trace.re ≤ (B * N).trace.re := by
  have p := positive_pair (sub_nonneg.mpr h) hn
  rwa [Matrix.sub_mul,trace_sub,Complex.sub_re,sub_nonneg] at p

theorem split_psd {A P : Matrix ο ο ℂ} (ha : A.PosSemidef) (hp : Pᴴ = P) :
    A ≤ (P*A*P + P*A*P) + ((1-P)*A*(1-P) + (1-P)*A*(1-P)) := by
  have h := ha.mul_mul_conjTranspose_same (P-(1-P))
  rw [conjTranspose_sub,conjTranspose_sub,conjTranspose_one,hp] at h
  apply Matrix.le_iff.mpr
  rw [show P*A*P + P*A*P + ((1-P)*A*(1-P) + (1-P)*A*(1-P)) - A =
      (P-(1-P))*A*(P-(1-P)) by noncomm_ring]
  exact h

theorem branch_bound {A N : Matrix ο ο ℂ} {U : Matrix ο (Fin k) ℂ} (hU : Uᴴ * U = 1)
    (ha : A.PosSemidef) (hn : 0 ≤ N) (cap : N ≤ 1) :
    (A*N).trace.re ≤ 2 * (A.trace.re * (Uᴴ * N * U).trace.re) +
      2 * ((1-U*Uᴴ)*A).trace.re := by
  let P := U*Uᴴ
  let Q := 1-P
  have hp : Pᴴ = P := by rw [show P = U*Uᴴ from rfl,conjTranspose_mul,conjTranspose_conjTranspose]
  have pp : P*P = P := by
    unfold P
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hU,Matrix.one_mul]
  have hq : Qᴴ = Q := by unfold Q; rw [conjTranspose_sub,conjTranspose_one,hp]
  have qq : Q*Q = Q := by
    unfold Q
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,pp,sub_self,sub_zero]
  have ax : A ≤ A.trace.re • (1 : Matrix ο ο ℂ) := by
    simpa only [Complex.coe_smul] using (loewnerLE_iff_le _ _).mp (psd_le_trace_re_smul_one ha)
  have ep := (Matrix.le_iff.mp ax).mul_mul_conjTranspose_same P
  rw [hp,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,pp] at ep
  have upper := pair_mono (Matrix.le_iff.mpr ep) hn
  rw [Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul] at upper
  have pe : (P * N).trace = (Uᴴ * N * U).trace := by
    unfold P
    rw [trace_mul_cycle Uᴴ N U]
  rw [pe] at upper
  have eq := ha.mul_mul_conjTranspose_same Q
  rw [hq] at eq
  have lower := pair_mono cap (Matrix.nonneg_iff_posSemidef.mpr eq)
  rw [Matrix.one_mul,trace_mul_comm N,trace_mul_cycle Q A Q,qq] at lower
  have p := pair_mono (split_psd ha hp) hn
  simp only [Matrix.add_mul,trace_add,Complex.add_re] at p
  change (A*N).trace.re ≤ 2 * (A.trace.re * (Uᴴ * N * U).trace.re) + 2 * (Q*A).trace.re
  dsimp only [Q] at lower ⊢
  linarith

end LieMemory
