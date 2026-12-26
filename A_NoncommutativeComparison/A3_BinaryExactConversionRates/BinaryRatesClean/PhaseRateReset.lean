import PhaseRateCone
import QuantumCommon.SpanConst

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000

variable {G : Type} [Fintype G] [DecidableEq G] {T S : Sq G}

theorem emit_constant (ht : IsQuantumState T) (hs : IsQuantumState S) (k : ℕ) :
    Emits (binaryRows T S) k (tensorPowerMat S k) (tensorPowerMat S k) := by
  obtain ⟨P,p⟩ := constant_state_channel (Fin k → G) _ (tensorPowerMat_isQuantumState hs k)
  refine ⟨1,one_pos,P,?_,?_⟩
  · change P.apply (tensorPowerMat S k) = _
    rw [p,tensorPowerMat_trace,hs.2,one_pow,one_smul]
  · change (1:ℝ) • P.apply (tensorPowerMat T k) = _
    rw [one_smul,p,tensorPowerMat_trace,ht.2,one_pow,one_smul]

theorem emit_reset (ht : IsQuantumState T) (hs : IsQuantumState S)
    {d : ℝ} (hd : d ∈ Set.Ioo (0:ℝ) 1) {m : ℕ} (hm : 0 < m) :
    Emits (binaryRows T S) m (tensorPowerMat S m)
      (tensorPowerMat (firstMix T S d) m - d^m • tensorPowerMat S m) := by
  have a : 0 < 1-d := sub_pos.mpr hd.2
  have idT : Emits (binaryRows T S) 1 (tensorPowerMat S 1) (tensorPowerMat T 1) :=
    emit_id (binaryRows T S) 1
  have one : tensorPowerMat (firstMix T S d) 1 =
      (1-d) • tensorPowerMat T 1 + d • tensorPowerMat S 1 := by
    ext i j : 1
    simp only [tensorPowerMat_apply, Fin.prod_univ_one, firstMix, Matrix.add_apply, Matrix.smul_apply]
  have mix : Emits (binaryRows T S) 1 (tensorPowerMat S 1) (tensorPowerMat (firstMix T S d) 1) := by
    rw [one]
    exact emit_add (emit_scale idT a) (emit_scale (emit_constant ht hs 1) hd.1)
  change 1 ≤ m at hm
  induction m, hm using Nat.le_induction with
  | base =>
    rw [one,pow_one,add_sub_cancel_right]
    exact emit_scale idT a
  | succ k _ ih =>
    have p := emit_add (emit_kron ih mix)
      (emit_kron (emit_scale (emit_constant ht hs k) (pow_pos hd.1 k)) (emit_scale idT a))
    have e : ((tensorPowerMat (firstMix T S d) k - d^k • tensorPowerMat S k) ⊗ₖ
        tensorPowerMat (firstMix T S d) 1) +
        ((d^k • tensorPowerMat S k) ⊗ₖ ((1-d) • tensorPowerMat T 1)) =
        (tensorPowerMat (firstMix T S d) k ⊗ₖ tensorPowerMat (firstMix T S d) 1) -
        d^(k+1) • (tensorPowerMat S k ⊗ₖ tensorPowerMat S 1) := by
      rw [one,pow_succ]
      ext i j : 1
      simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,kroneckerMap_apply,
        Complex.real_smul,Complex.ofReal_mul]
      ring
    rw [e] at p
    rw [tensor_split S k 1,tensor_split (firstMix T S d) k 1]
    exact emit_relabel p (splitWord G k 1)

end ArcRates
#print axioms ArcRates.emit_constant
#print axioms ArcRates.emit_reset