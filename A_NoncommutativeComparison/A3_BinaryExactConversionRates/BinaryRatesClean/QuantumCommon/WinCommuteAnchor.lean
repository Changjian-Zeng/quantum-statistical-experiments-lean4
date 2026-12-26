import QuantumCommon.WinBase

/-! Transport of a support constraint through a channel.
    A rank-one marginal is fixed exactly, with its entire trace. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1100000

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
  [DecidableEq U] [DecidableEq V] [DecidableEq W]

theorem winCommute_support (T : CPTPMap U V) {X Y : Sq U} (hx : X.PosSemidef)
    (hy : Y.PosSemidef) {F : Sq U} (he : X = Y * F)
    {Q : Sq V} (hq : Q * T.apply Y = T.apply Y) :
    Q * T.apply X = T.apply X := by
  have h := channel_range_mono T hx hy (by
    rintro _ ⟨v,rfl⟩
    refine ⟨F *ᵥ v, ?_⟩
    change Y *ᵥ (F *ᵥ v) = X *ᵥ v
    rw [Matrix.mulVec_mulVec, he])
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec]
  obtain ⟨v,hv⟩ := h ⟨Pi.single i 1,rfl⟩
  change T.apply Y *ᵥ v = T.apply X *ᵥ Pi.single i 1 at hv
  rw [← hv, Matrix.mulVec_mulVec, hq]

omit [DecidableEq V] in
theorem winCommute_pure {X : Sq V} (hx : IsQuantumState X) (L : Matrix V Unit ℂ)
    (hl : (L * Lᴴ) * X = X) : X = L * Lᴴ := by
  have hr := congrArg Matrix.conjTranspose hl
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hx.1.1.eq] at hr
  have he : Lᴴ * X * L = 1 := by
    have h : (Lᴴ * X * L).trace = 1 := by
      rw [trace_mul_cycle, hl, hx.2]
    rw [Matrix.trace, Fintype.sum_unique, diag_apply] at h
    ext a b
    cases a
    cases b
    simpa only [Matrix.one_apply_eq] using h
  calc
    X = (L * Lᴴ) * X * (L * Lᴴ) := by rw [hl,hr]
    _ = L * (Lᴴ * X * L) * Lᴴ := by simp only [Matrix.mul_assoc]
    _ = L * Lᴴ := by rw [he, Matrix.mul_one]

theorem winCommute_drop_mul (X : Sq (V × W)) (Q : Sq V) :
    Q * (binChannel_drop V W).apply X =
      (binChannel_drop V W).apply ((Q ⊗ₖ (1 : Sq W)) * X) := by
  ext i j : 1
  simp [Matrix.mul_apply, binChannel_drop_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Finset.mul_sum, mul_ite, ite_mul]
  rw [Finset.sum_comm]

variable {Z : Sq U} {S R : Sq W} {L : Matrix V Unit ℂ}

theorem winCommute_anchor (hz : IsQuantumState Z) (hs : IsQuantumState S)
    (hr : IsQuantumState R) (hl : Lᴴ * L = 1)
    {F : Sq W} (he : R = S * F) (T : CPTPMap (U × W) (V × W))
    (ht : T.apply (Z ⊗ₖ S) = (L * Lᴴ) ⊗ₖ S) :
    let X := T.apply (Z ⊗ₖ R)
    let K := (1 : Sq V) ⊗ₖ binFlagProj S
    K * X * Kᴴ = X ∧ (binChannel_drop V W).apply X = L * Lᴴ := by
  intro X K
  have hx : IsQuantumState X :=
    ⟨T.apply_posSemidef (hz.1.kronecker hr.1), by
      unfold X
      rw [T.apply_trace, trace_kronecker, hz.2, hr.2, one_mul]⟩
  have hf : Z ⊗ₖ R = (Z ⊗ₖ S) * ((1 : Sq U) ⊗ₖ F) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, he]
  have hk : K * X = X := by
    apply winCommute_support T (hz.1.kronecker hr.1) (hz.1.kronecker hs.1) hf
    unfold K
    rw [ht, ← mul_kronecker_mul, Matrix.one_mul, binFlagProj_fix]
  have hp : ((L * Lᴴ) ⊗ₖ (1 : Sq W)) * X = X := by
    apply winCommute_support T (hz.1.kronecker hr.1) (hz.1.kronecker hs.1) hf
    rw [ht, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc L, ← Matrix.mul_assoc Lᴴ,
      hl, Matrix.one_mul]
  constructor
  · have hh := congrArg Matrix.conjTranspose hk
    rw [conjTranspose_mul, hx.1.1.eq] at hh
    rw [hk, hh]
  · refine winCommute_pure ⟨(binChannel_drop V W).apply_posSemidef hx.1,
      ((binChannel_drop V W).apply_trace _).trans hx.2⟩ L ?_
    rw [winCommute_drop_mul, hp]

end QuantumCommon
