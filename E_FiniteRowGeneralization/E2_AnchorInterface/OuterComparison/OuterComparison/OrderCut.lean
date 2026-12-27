import RowSupport.ScaleOrder

/-! Testing the system register against every vector reduces an operator
comparison to cancellation of the least auxiliary domination factor. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder

variable {I J H : Type} [Fintype J] [Fintype H]
  {A B : Sq I} {C D : Sq J} {K L : Sq H} {c : ℝ}

theorem outer_tensor_test [DecidableEq H] (v : J → ℂ) (hc : C.PosSemidef) (K : Sq H) :
    let W : Matrix (J × H) H ℂ := of fun i j => v i.1 * (1 : Sq H) i.2 j
    Wᴴ * (C ⊗ₖ K) * W = (star v ⬝ᵥ (C *ᵥ v)).re • K := by
  intro W
  have e : ((star v ⬝ᵥ (C *ᵥ v)).re : ℂ) = star v ⬝ᵥ (C *ᵥ v) :=
    Complex.ext rfl (Complex.nonneg_iff.mp (hc.dotProduct_mulVec_nonneg v)).2
  ext a b : 1
  rw [Matrix.smul_apply, Complex.real_smul, e]
  simp [Matrix.mul_apply, W, Fintype.sum_prod_type, Matrix.one_apply,
    apply_ite star, mul_ite, ite_mul, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem outer_order_cancel (_ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hd : D.PosSemidef)
    (hk : IsQuantumState K) (hl : IsQuantumState L) (sub : supportedIn K L)
    (T : Sq (I × H) →ₗ[ℂ] Sq (J × H))
    (pos : ∀ M, M.PosSemidef → (T M).PosSemidef)
    (e : T (A ⊗ₖ K) = C ⊗ₖ K) (f : T (B ⊗ₖ L) = D ⊗ₖ L)
    (h : 0 ≤ c) (hab : (c • B - A).PosSemidef) : (c • D - C).PosSemidef := by
  classical
  have hh := (hd.smul h).isHermitian.sub hc.isHermitian
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hh,fun v =>
    Complex.nonneg_iff.mpr ⟨?_,(hh.im_star_dotProduct_mulVec_self v).symm⟩⟩
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
    Complex.smul_re, smul_eq_mul, sub_nonneg]
  apply row_scale_cancel hk hl sub (mul_nonneg h (hd.re_dotProduct_nonneg v))
  intro r hr hrk
  have p := short_kron_le (hb.smul h) hk.1 hab hrk
  rw [smul_kronecker, kronecker_smul, smul_smul] at p
  have t := pos _ p
  have m (s : ℝ) (R : Sq (I × H)) : T (s • R) = s • T R :=
    (T.restrictScalars ℝ).map_smul s R
  rw [map_sub,m,f,e] at t
  let W : Matrix (J × H) H ℂ := of fun i j => v i.1 * (1 : Sq H) i.2 j
  have out := t.conjTranspose_mul_mul_same W
  have g : Wᴴ * (D ⊗ₖ L) * W = (star v ⬝ᵥ (D *ᵥ v)).re • L := outer_tensor_test v hd L
  have k : Wᴴ * (C ⊗ₖ K) * W = (star v ⬝ᵥ (C *ᵥ v)).re • K := outer_tensor_test v hc K
  rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, g,k,
    smul_smul, mul_comm c r, mul_assoc] at out

theorem outer_trace_cancel [Fintype I] (ha : A.PosSemidef) (hk : IsQuantumState K)
    (T : Sq (I × H) →ₗ[ℂ] Sq (J × H))
    (ht : ∀ M, M.PosSemidef → (T M).trace.re ≤ M.trace.re)
    (e : T (A ⊗ₖ K) = C ⊗ₖ K) : C.trace.re ≤ A.trace.re := by
  have g := ht _ (ha.kronecker hk.1)
  rwa [e,trace_kronecker,trace_kronecker,hk.2,mul_one,mul_one] at g

end QuantumCommon
