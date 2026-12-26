import QuantumSpectral.Rounding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A weighted pair of complementary effects for arbitrary complex splits. -/
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

private theorem inverse_effect {D : Mat (Fin m)} (hd : D.PosSemidef) :
    ∃ U : Mat (Fin m), U * (1+D) = 1 ∧ Eff U := by
  let C := 1+D
  have pc : C.PosDef := PosDef.one.add_posSemidef hd
  let U := C⁻¹
  have pu : U.PosSemidef := pc.inv.posSemidef
  have u : U*C = 1 := nonsing_inv_mul C ((isUnit_iff_isUnit_det C).mp pc.isUnit)
  have v : C*U = 1 := mul_eq_one_comm.mp u
  refine ⟨U,u,pu,?_⟩
  have h : (C*C-C).PosSemidef := by
    have k := Matrix.posSemidef_conjTranspose_mul_self D
    rw [show Dᴴ = D from hd.1] at k
    rw [show C*C-C = D+D*D by unfold C; noncomm_ring]
    exact hd.add k
  have z := h.conjTranspose_mul_mul_same U
  rwa [show Uᴴ = U from pu.1, Matrix.mul_sub, ← Matrix.mul_assoc, u, Matrix.one_mul,
    Matrix.sub_mul, v, Matrix.one_mul] at z

private theorem weighted_inverse (c : ℝ) (hc : 0 < c) (X Y : Mat (Fin m))
    (h : X + Y = 1) :
    ∃ M : Mat (Fin m), M * ((1+c) • (Xᴴ*X) + (1+1/c) • (Yᴴ*Y)) = 1 ∧ Eff M := by
  have eq : (1+c) • (Xᴴ*X) + (1+1/c) • (Yᴴ*Y) =
      1 + (1/c) • ((c • X-Y)ᴴ * (c • X-Y)) := by
    have e : (X+Y)ᴴ * (X+Y) = 1 := by simp [h]
    conv_rhs => lhs; rw [← e]
    simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, star_trivial,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, add_smul, one_smul, smul_sub, smul_smul,
      show 1/c * c = 1 by field_simp, show 1/c * (c*c) = c by field_simp]
    abel
  rw [eq]
  exact inverse_effect ((posSemidef_conjTranspose_mul_self _).smul (by positivity : 0 ≤ 1/c))

private theorem weighted_columns (c : ℝ) (hc : 0 < c) (X Y M N : Mat (Fin m))
    (h : X + Y = 1)
    (hm : M * ((1+c) • (Xᴴ*X) + (1+1/c) • (Yᴴ*Y)) = 1)
    (hn : N * ((1+c) • (X*Xᴴ) + (1+1/c) • (Y*Yᴴ)) = 1) :
    (1+c) • (X*M*Xᴴ) + (1+1/c) • (Yᴴ*N*Y) = 1 := by
  have comm : Y * X = X * Y := by
    rw [show X = 1 - Y from eq_sub_of_add_eq h, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul]
  have adj : Xᴴ * Yᴴ = Yᴴ * Xᴴ := by
    simpa only [conjTranspose_mul] using congrArg conjTranspose comm
  have prod : (1+1/c)*c = 1+c := by field_simp; ring
  let C := fromBlocks X Yᴴ Y (-(c • Xᴴ))
  let D := fromBlocks ((1+c) • (M * Xᴴ)) ((1+1/c) • (M * Yᴴ))
    ((1+1/c) • (N * Y)) (-((1+1/c) • (N * X)))
  have left : D * C = 1 := by
    unfold D C
    rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc] using hm
    · rw [mul_neg, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, prod,
        Matrix.mul_assoc, Matrix.mul_assoc M Yᴴ, adj, add_neg_cancel]
    · rw [neg_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc N X,
        comm, add_neg_cancel]
    · rw [neg_mul_neg, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, prod,
        add_comm]
      simpa only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc] using hn
  have right : C * D = 1 := mul_eq_one_comm.mp left
  unfold C D at right
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at right
  simpa only [Matrix.mul_smul, Matrix.mul_assoc] using right.1

theorem biased_order (c : ℝ) (hc : 0 < c) (X Y : Mat (Fin m)) (h : X+Y=1) :
    ∃ T : Mat (Fin m), Eff T ∧ 1-T ≤ (1+c) • (X*Xᴴ) ∧ T ≤ (1+1/c) • (Yᴴ*Y) := by
  obtain ⟨M,hm,pm,cm⟩ := weighted_inverse c hc X Y h
  have e : Xᴴ + Yᴴ = 1 := by rw [← conjTranspose_add,h,conjTranspose_one]
  obtain ⟨N,hn,pn,cn⟩ := weighted_inverse c hc Xᴴ Yᴴ e
  rw [conjTranspose_conjTranspose,conjTranspose_conjTranspose] at hn
  have left : 1 - (1+1/c) • (Yᴴ*N*Y) = (1+c) • (X*M*Xᴴ) :=
    (sub_eq_iff_eq_add).mpr (weighted_columns c hc X Y M N h hm hn).symm
  have a : 0 ≤ 1+c := by positivity
  have b : 0 ≤ 1+1/c := by positivity
  refine ⟨_, ⟨(pn.conjTranspose_mul_mul_same Y).smul b, ?_⟩, ?_, ?_⟩
  · rw [left]
    exact (pm.mul_mul_conjTranspose_same X).smul a
  · rw [left,Matrix.le_iff,← smul_sub]
    apply PosSemidef.smul _ a
    have k := cm.mul_mul_conjTranspose_same X
    rwa [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at k
  · rw [Matrix.le_iff,← smul_sub]
    apply PosSemidef.smul _ b
    have k := cn.conjTranspose_mul_mul_same Y
    rwa [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at k

end QuantumSpectral
