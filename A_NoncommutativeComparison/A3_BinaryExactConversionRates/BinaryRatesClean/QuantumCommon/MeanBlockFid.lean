import QuantumCommon.OrderNonorth
import QuantumCommon.SignedTest

/-! Uhlmann fidelity through exact block conversion with an exactly
returned, nonorthogonal pair. This argument uses no commutativity
or dimension bound and includes both empty-word conventions. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1600000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B : Sq I} {K L : Sq J} {n m : ℕ}

theorem mean_fid_sqrt_pos (A : Sq I) : (CFC.sqrt A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)

theorem mean_fid_sandwich (A : Sq I) (hb : B.PosSemidef) :
    (CFC.sqrt A * B * CFC.sqrt A).PosSemidef := by
  simpa only [(mean_fid_sqrt_pos A).1.eq] using hb.mul_mul_conjTranspose_same (CFC.sqrt A)

theorem mean_fid_trace (A B : Sq I) :
    (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace = (rootFidelity A B : ℂ) := by
  exact Complex.ext rfl (Complex.nonneg_iff.mp
    (mean_fid_sqrt_pos (CFC.sqrt A * B * CFC.sqrt A)).trace_nonneg).2.symm

theorem mean_fid_sqrt_kron (ha : A.PosSemidef) (hk : K.PosSemidef) :
    CFC.sqrt (A ⊗ₖ K) = CFC.sqrt A ⊗ₖ CFC.sqrt K := by
  have h := (mean_fid_sqrt_pos A).kronecker (mean_fid_sqrt_pos K)
  have e := CFC.sqrt_sq _ h.nonneg
  rwa [sq,← mul_kronecker_mul,CFC.sqrt_mul_sqrt_self A ha.nonneg,
    CFC.sqrt_mul_sqrt_self K hk.nonneg] at e

theorem mean_fid_sqrt_power (ha : A.PosSemidef) (n : ℕ) :
    CFC.sqrt (tensorPowerMat A n) = tensorPowerMat (CFC.sqrt A) n := by
  have e := CFC.sqrt_sq _ (tensorPowerMat_posSemidef (mean_fid_sqrt_pos A) n).nonneg
  rwa [sq,tensorPowerMat_mul,CFC.sqrt_mul_sqrt_self A ha.nonneg] at e

theorem mean_fid_kron (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hk : K.PosSemidef) (hl : L.PosSemidef) :
    rootFidelity (A ⊗ₖ K) (B ⊗ₖ L) = rootFidelity A B * rootFidelity K L := by
  apply Complex.ofReal_injective
  rw [← mean_fid_trace,mean_fid_sqrt_kron ha hk,← mul_kronecker_mul,← mul_kronecker_mul,
    mean_fid_sqrt_kron (mean_fid_sandwich _ hb) (mean_fid_sandwich _ hl),
    trace_kronecker,mean_fid_trace,mean_fid_trace,Complex.ofReal_mul]

theorem mean_fid_power (ha : A.PosSemidef) (hb : B.PosSemidef) (n : ℕ) :
    rootFidelity (tensorPowerMat A n) (tensorPowerMat B n) = rootFidelity A B ^ n := by
  apply Complex.ofReal_injective
  rw [← mean_fid_trace,mean_fid_sqrt_power ha,tensorPowerMat_mul,tensorPowerMat_mul,
    mean_fid_sqrt_power (mean_fid_sandwich _ hb),tensorPowerMat_trace,mean_fid_trace,
    Complex.ofReal_pow]

theorem mean_fid_positive (ha : A.PosSemidef) (hb : B.PosSemidef) (hne : A*B ≠ 0) :
    0 < rootFidelity A B := by
  obtain ⟨h,hiff⟩ := positive_trace_product ha hb
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp h
  have hpos : 0 < (A*B).trace.re := hr.lt_of_ne
    fun e => hne (hiff.mp (Complex.ext e.symm hi.symm))
  have hs := hpos.trans_le (rootFidelity_sq_ge_trace_mul ha hb)
  exact (rootFidelity_nonneg A B).lt_of_ne fun e => by rw [← e] at hs; norm_num at hs

theorem overlap_fidelity_order {X : Fin 2 → Sq I} {Y : Fin 2 → Sq J}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : overlapBlocks X Y n m) :
    rootFidelity (X 0) (X 1)^n ≤ rootFidelity (Y 0) (Y 1)^m := by
  obtain ⟨κ,f,d,K,L,hk,hl,hne,Φ,hΦ⟩ := h
  have h₀ := tensorPowerMat_posSemidef (hx 0).1 n
  have h₁ := tensorPowerMat_posSemidef (hx 1).1 n
  have g₀ := tensorPowerMat_posSemidef (hy 0).1 m
  have g₁ := tensorPowerMat_posSemidef (hy 1).1 m
  have ht := rootFidelity_cptp_mono Φ (h₀.kronecker hk.1) (h₁.kronecker hl.1)
  have e₀ : Φ.apply (tensorPowerMat (X 0) n ⊗ₖ K) = tensorPowerMat (Y 0) m ⊗ₖ K := hΦ 0
  have e₁ : Φ.apply (tensorPowerMat (X 1) n ⊗ₖ L) = tensorPowerMat (Y 1) m ⊗ₖ L := hΦ 1
  rw [e₀,e₁,mean_fid_kron h₀ h₁ hk.1 hl.1,mean_fid_kron g₀ g₁ hk.1 hl.1,
    mean_fid_power (hx 0).1 (hx 1).1,mean_fid_power (hy 0).1 (hy 1).1] at ht
  exact le_of_mul_le_mul_right ht (mean_fid_positive hk.1 hl.1 hne)

end QuantumCommon
