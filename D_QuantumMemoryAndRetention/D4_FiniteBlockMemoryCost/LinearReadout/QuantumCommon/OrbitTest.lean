import QuantumCommon.Core

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}
variable {F : Type} [Fintype F] [DecidableEq F]

open Real
open scoped Classical

variable {I T : Type} [Fintype I] [Fintype T]

def successField (R : T → Matrix F F ℂ) (a : T → ℝ) :=
  ∑ x, (a x:ℂ) • R x

omit [Fintype F] [DecidableEq F] in
theorem success_pos {R : T → Matrix F F ℂ} {a : T → ℝ}
    (hr : ∀ x, (R x).PosSemidef) (ha : ∀ x, 0 ≤ a x) :
    (successField R a).PosSemidef :=
  Matrix.posSemidef_sum _ fun x _ => (hr x).smul (by exact_mod_cast ha x)

omit [Fintype F] in
theorem success_le {R : T → Matrix F F ℂ} {a : T → ℝ} {L : ℝ}
    (hr : ∀ x, (R x).PosSemidef) (hs : ∑ x, R x = 1)
    (ha : ∀ x, a x ≤ L) :
    successField R a ≤ (L:ℂ) • (1 : Matrix F F ℂ) := by
  unfold successField
  rw [← hs,Finset.smul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← sub_nonneg, ← sub_smul]
  exact ((hr x).smul (by exact_mod_cast sub_nonneg.mpr (ha x))).nonneg

omit [Fintype F] in
/-- Each test reads the same measurement. The concentration bound is imposed
on each possible reported outcome, before seeing the input. -/
theorem success_average {R : T → Matrix F F ℂ} {a : I → T → ℝ} {L : ℝ}
    (hr : ∀ x, (R x).PosSemidef) (hs : ∑ x, R x = 1)
    (p : I → ℝ) (ha : ∀ x, ∑ i, p i * a i x ≤ L) :
    ∑ i, (p i:ℂ) • successField R (a i) ≤ (L:ℂ) • (1 : Matrix F F ℂ) := by
  simp only [successField,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  exact success_le hr hs ha

omit [Fintype F] in
theorem success_effect {R : T → Matrix F F ℂ} {a : T → ℝ}
    (hr : ∀ x, (R x).PosSemidef) (hs : ∑ x, R x = 1)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, a x ≤ 1) :
    (successField R a).PosSemidef ∧ successField R a ≤ 1 := by
  exact ⟨success_pos hr ha,by simpa using success_le hr hs hb⟩

end QuantumCommon
