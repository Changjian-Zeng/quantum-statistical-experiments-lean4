import QuantumCommon.Control
import QuantumCommon.SpanConst
import Base

/-! The outer block is measured once. The complementary branch
prepares the same state for every input hypothesis. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A P : Sq I} {Y D Q : Sq J} {X : τ → Sq I}

omit [DecidableEq I] in
theorem outer_real_trace (ha : A.PosSemidef) : (A.trace.re : ℂ) = A.trace :=
  Complex.ext rfl (Complex.nonneg_iff.mp ha.trace_nonneg).2

theorem outer_complement (hp : P.IsHermitian) (hp' : P * P = P) :
    (1 - P)ᴴ * (1 - P) = 1 - P := by
  rw [conjTranspose_sub, conjTranspose_one, hp.eq, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, hp', sub_self, sub_zero]

theorem outer_residual (hp : P.IsHermitian) (hp' : P * P = P) (A : Sq I) :
    ((1 - P) * A * (1 - P)ᴴ).trace = A.trace - (P * A * P).trace := by
  rw [trace_mul_cycle, outer_complement hp hp', Matrix.sub_mul, Matrix.one_mul,
    trace_sub, trace_mul_cycle P A P, hp']

theorem outer_mass_bounds (hx : IsQuantumState A) (hp : P.IsHermitian) (hp' : P * P = P) :
    (P * A * P).PosSemidef ∧ 0 ≤ (P * A * P).trace.re ∧ (P * A * P).trace.re ≤ 1 := by
  have hs := hx.1.mul_mul_conjTranspose_same P
  rw [hp.eq] at hs
  have hn := (Complex.nonneg_iff.mp
    (hx.1.mul_mul_conjTranspose_same (1 - P)).trace_nonneg).1
  rw [outer_residual hp hp', hx.2, Complex.sub_re, Complex.one_re] at hn
  exact ⟨hs, (Complex.nonneg_iff.mp hs.trace_nonneg).1, sub_nonneg.mp hn⟩

theorem outer_switch (hp : P.IsHermitian) (hp' : P * P = P)
    (hy : IsQuantumState Y) (U : CPTPMap I J) :
    ∃ T : CPTPMap I J, ∀ W : Sq I, IsQuantumState W →
      T.apply W = (1 - (P * W * P).trace.re) • Y + U.apply (P * W * P) := by
  obtain ⟨V,hV⟩ := constant_state_channel I Y hy
  let branch (R : CPTPMap I J) (S : Sq I) : CPMap I J :=
    ⟨R.krausLen,fun j => R.kraus j * S⟩
  have gram (R : CPTPMap I J) (S : Sq I) : (branch R S).krausSum = Sᴴ * S := by
    calc
      _ = Sᴴ * (∑ i, (R.kraus i)ᴴ * R.kraus i) * S := by
        simp only [branch, CPMap.krausSum, conjTranspose_mul,
          Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = _ := by rw [R.trace_preserving, Matrix.mul_one]
  have act (R : CPTPMap I J) (S W : Sq I) :
      (branch R S).apply W = R.apply (S * W * Sᴴ) := by
    simp only [branch, CPMap.apply, CPTPMap.apply, conjTranspose_mul, Matrix.mul_assoc]
  have ht : (branch V (1-P)).krausSum + (branch U P).krausSum = 1 := by
    rw [gram, gram, outer_complement hp hp', hp.eq, hp', sub_add_cancel]
  obtain ⟨T,hT⟩ := merge_cp_branches _ _ ht
  refine ⟨T,fun W hw => ?_⟩
  rw [hT, act, act, hp.eq, hV, outer_residual hp hp', hw.2,
    ← Complex.coe_smul, Complex.ofReal_sub, Complex.ofReal_one,
    outer_real_trace (outer_mass_bounds hw hp hp').1]

theorem outer_refill (hq : Q.IsHermitian) (hq' : Q * Q = Q) (hy : IsQuantumState Y) :
    ∃ T : CPTPMap J J, ∀ W : Sq J, IsQuantumState W →
      T.apply W = (1 - (Q * W * Q).trace.re) • Y + Q * W * Q := by
  simpa only [CPTPMap.id_apply] using outer_switch hq hq' hy (CPTPMap.id J)

omit [DecidableEq J] in
theorem outer_complete (hy : IsQuantumState Y) (hd : D.PosSemidef)
    (ht : D.trace.re ≤ 1) : IsQuantumState ((1 - D.trace.re) • Y + D) := by
  refine ⟨(hy.1.smul (sub_nonneg.mpr ht)).add hd,?_⟩
  rw [trace_add, trace_smul, hy.2, Complex.real_smul, mul_one, Complex.ofReal_sub,
    Complex.ofReal_one, outer_real_trace hd, sub_add_cancel]

theorem outer_prepare (hx : ∀ i, IsQuantumState (X i)) (hp : P.IsHermitian) (hp' : P * P = P)
    (hy : IsQuantumState Y) (hd : D.PosSemidef) (ht : D.trace.re ≤ 1) :
    Exact X (fun i => (1 - (P * X i * P).trace.re * D.trace.re) • Y +
      (P * X i * P).trace.re • D) := by
  obtain ⟨U,hU⟩ := constant_state_channel I _ (outer_complete hy hd ht)
  obtain ⟨T,hT⟩ := outer_switch hp hp' hy U
  refine ⟨T,fun i => ?_⟩
  dsimp only
  rw [hT _ (hx i), hU, ← outer_real_trace (outer_mass_bounds (hx i) hp hp').1,
    Complex.coe_smul, Complex.ofReal_re, smul_add, smul_smul, ← add_assoc, ← add_smul]
  congr 2
  ring

theorem outer_prepared_state (hx : ∀ i, IsQuantumState (X i)) (hp : P.IsHermitian)
    (hp' : P * P = P) (hy : IsQuantumState Y) (hd : D.PosSemidef) (ht : D.trace.re ≤ 1)
    (i : τ) : IsQuantumState ((1 - (P * X i * P).trace.re * D.trace.re) • Y +
      (P * X i * P).trace.re • D) := by
  obtain ⟨T,hT⟩ := outer_prepare hx hp hp' hy hd ht
  dsimp only at hT
  rw [← hT i]
  exact ⟨T.apply_posSemidef (hx i).1, (T.apply_trace _).trans (hx i).2⟩

end QuantumCommon
