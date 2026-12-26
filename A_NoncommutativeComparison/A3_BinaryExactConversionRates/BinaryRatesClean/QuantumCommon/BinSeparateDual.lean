import QuantumCommon.BinSeparate
import QuantumCommon.BinPositive

noncomputable section
open Matrix Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace QuantumCommon
variable {G H W : Type} [Fintype G] [Fintype H] [Fintype W]
  [DecidableEq G] [DecidableEq H] [DecidableEq W]

set_option maxHeartbeats 1000000
variable {A : Matrix H H ℂ} {B : Matrix G G ℂ} {J : Matrix H W ℂ} {V : Matrix G W ℂ}

theorem binSeparate_weak (hA : A.PosSemidef) (hB : B.PosSemidef) (hJ : Jᴴ * J = 1)
    (hn : ¬ ∃ K : Matrix G H ℂ, K * J = V ∧ (1 - K * Kᴴ).PosSemidef ∧
      (B - K * A * Kᴴ).PosSemidef) :
    ∃ (P Q : Matrix G G ℂ) (u : ℝ), P.PosSemidef ∧ Q.PosSemidef ∧
      P.trace.re + (Q * B).trace.re < u ∧ ∀ K : Matrix G H ℂ, K * J = V →
      u < (P * (K * Kᴴ)).trace.re + (Q * (K * A * Kᴴ)).trace.re := by
  have he : (1,B) ∉ binUpper A J V := by
    rintro ⟨K, hk, h₁, h₂⟩
    exact hn ⟨K,hk,Matrix.le_iff.mp h₁,Matrix.le_iff.mp h₂⟩
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_point_closed
    (binUpper_convex hA J V) (binUpper_closed A J V) he
  let g := f.comp (ContinuousLinearMap.inl ℝ (Matrix G G ℂ) (Matrix G G ℂ))
  let h := f.comp (ContinuousLinearMap.inr ℝ (Matrix G G ℂ) (Matrix G G ℂ))
  have hg : ∀ X : Matrix G G ℂ, X.PosSemidef → 0 ≤ g X :=
    fun _ hx => binUpper_nonneg hJ hu hx PosSemidef.zero
  have hh : ∀ X : Matrix G G ℂ, X.PosSemidef → 0 ≤ h X :=
    fun _ hx => binUpper_nonneg hJ hu PosSemidef.zero hx
  obtain ⟨P,hP,gP⟩ := binPositive_trace g hg
  obtain ⟨Q,hQ,hQ'⟩ := binPositive_trace h hh
  have hrep (X Y : Matrix G G ℂ) (hX : X.PosSemidef) (hY : Y.PosSemidef) :
      f (X,Y) = (P * X).trace.re + (Q * Y).trace.re := by
    rw [← gP X hX.1, ← hQ' Y hY.1]
    change f (X,Y) = f (X,0) + f (0,Y)
    rw [← map_add]
    simp
  refine ⟨P,Q,u,hP,hQ,?_,?_⟩
  · rw [hrep _ _ PosSemidef.one hB, Matrix.mul_one] at hf
    exact hf
  · intro K hk
    rw [← hrep _ _ (posSemidef_self_mul_conjTranspose K) (hA.mul_mul_conjTranspose_same K)]
    exact hu _ ⟨K,hk,le_rfl,le_rfl⟩

theorem binSeparate_bump (P X : Matrix G G ℂ) (r : ℝ) :
    ((r • (1 : Matrix G G ℂ) + P) * X).trace.re = r * X.trace.re + (P * X).trace.re := by
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_add, trace_smul,
    Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]

/-- Strict separation yields strictly positive multipliers. The same perturbation
    works for the entire unbounded set of interpolants. -/
theorem binSeparate (hA : A.PosSemidef) (hB : B.PosSemidef) (hJ : Jᴴ * J = 1)
    (hn : ¬ ∃ K : Matrix G H ℂ, K * J = V ∧ (1 - K * Kᴴ).PosSemidef ∧
      (B - K * A * Kᴴ).PosSemidef) :
    ∃ P Q : Matrix G G ℂ, P.PosDef ∧ Q.PosDef ∧ ∀ K : Matrix G H ℂ, K * J = V →
      P.trace.re + (Q * B).trace.re <
        (P * (K * Kᴴ)).trace.re + (Q * (K * A * Kᴴ)).trace.re := by
  obtain ⟨P,Q,u,hp,hq,hu,hk⟩ := binSeparate_weak hA hB hJ hn
  let I : Matrix G G ℂ := 1
  let r := (u - (P.trace.re + (Q * B).trace.re)) / (I.trace.re + B.trace.re + 1)
  have hi : I.PosSemidef := PosSemidef.one
  have hi' := (Complex.nonneg_iff.mp hi.trace_nonneg).1
  have hb' := (Complex.nonneg_iff.mp hB.trace_nonneg).1
  have hd : 0 < I.trace.re + B.trace.re + 1 := by linarith only [hi',hb']
  have hr : 0 < r := div_pos (sub_pos.mpr hu) hd
  have hm : r * (I.trace.re + B.trace.re + 1) = u - (P.trace.re + (Q * B).trace.re) :=
    div_mul_cancel₀ _ hd.ne'
  have hI : (r • I).PosDef := PosDef.one.smul hr
  refine ⟨r • I + P,r • I + Q,hI.add_posSemidef hp,hI.add_posSemidef hq,?_⟩
  intro K hK
  have h₁ := (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose K).trace_nonneg).1
  have h₂ := (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same K).trace_nonneg).1
  have he : (r • I + P).trace.re = r * I.trace.re + P.trace.re := by
    rw [trace_add, trace_smul, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
  rw [he, binSeparate_bump, binSeparate_bump, binSeparate_bump]
  linarith only [hr,hm,hk K hK,mul_nonneg hr.le h₁,mul_nonneg hr.le h₂]

end QuantumCommon
