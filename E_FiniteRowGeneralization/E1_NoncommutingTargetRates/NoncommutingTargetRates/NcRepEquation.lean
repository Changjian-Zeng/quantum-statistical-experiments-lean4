import NcManyTP
import NcManyRestrict
import NcFloorChannel
import QuantumCommon.CalibMix

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

variable {m : ℕ} {D R S T : Type} [Fintype D] [Fintype R] [DecidableEq R]
    [Fintype S] [Fintype T] [DecidableEq T] {P : Matrix T T ℝ}

omit [DecidableEq R] in
theorem action_sub_row (A B : Super m D R Unit) (Z : Sq (Space m D R)) :
    ActionMap (A - B) Z = ActionMap A Z - ActionMap B Z := by
  ext x y
  rw [action_apply,Matrix.sub_apply,action_apply,action_apply]
  simp only [Matrix.sub_apply,sub_mul,sum_sub_distrib]

omit [DecidableEq T] in
theorem row_apply (Q : Type) [Fintype Q] [DecidableEq Q] (u : U)
    (γ : ℝ) (q : T → ℝ) (p : T → S → ℝ) (A : T → S → Super m U R Unit)
    (Z : Sq (Space m (U ⊕ Q) R)) :
    ActionMap (FloorMix Q u γ q p A) Z =
      ∑ i, (q i : ℂ) • (ActionMap (FloorSuper m U Q R γ) Z -
        ∑ j, (p i j : ℂ) • ActionMap (ExtendSlots (LiftSlot Q u) (A i j)) Z) := by
  rw [floor_mix_apply]
  simp only [action_sum_super,action_smul_super,action_sub_row]

theorem row_mass (hinv : IsUnit P.det) (p : T → S → ℝ)
    (hp : ∀ i, (∑ j, P i j) + ∑ k, p i k = 1) (t : T) :
    ∑ i, P⁻¹ t i * (1 - ∑ k, p i k) = 1 := by
  have hh := congrFun (show P⁻¹ *ᵥ (P *ᵥ fun _ => (1:ℝ)) = fun _ => 1 by
    rw [mulVec_mulVec,Matrix.nonsing_inv_mul P hinv,one_mulVec]) t
  simp only [show ∀ i, 1 - ∑ k, p i k = ∑ j, P i j from
    fun i => (sub_eq_iff_eq_add.mpr (hp i).symm)]
  simpa [Matrix.mulVec,dotProduct] using hh

theorem row_trace (Q : Type) [Fintype Q] [DecidableEq Q] (u : U) (γ : ℝ)
    (hinv : IsUnit P.det) (p : T → S → ℝ) (hp : ∀ i, (∑ j, P i j) + ∑ k, p i k = 1)
    (A : T → S → Super m U R Unit)
    (ha : ∀ i j Z, (ActionMap (A i j) Z).trace = Z.trace)
    (t : T) (Z : Sq (Space m (U ⊕ Q) R)) :
    (ActionMap (FloorMix Q u γ (P⁻¹ t) p A) Z).trace = Z.trace := by
  let _ : Nonempty U := ⟨u⟩
  have he (i j) : (ActionMap (ExtendSlots (LiftSlot Q u) (A i j)) Z).trace = Z.trace := by
    simpa only [action_grid] using many_tp Q u (ActionMap (A i j)) (ha i j) Z
  rw [row_apply]
  simp only [trace_sum,trace_smul,trace_sub,he,floor_super_trace,smul_eq_mul,← sum_mul]
  have hm := congrArg Complex.ofReal (row_mass hinv p hp t)
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one] at hm
  conv_rhs => rw [← one_mul Z.trace,← hm]
  simp only [sum_mul,mul_assoc,sub_mul,one_mul]

theorem row_balance (Q : Type) [Fintype Q] [DecidableEq Q] (u : U) (γ : ℝ)
    (hinv : IsUnit P.det) (p : T → S → ℝ)
    (A : T → S → Super m U R Unit) (i : T) (Z : Sq (Space m U R)) :
    (∑ t, (P i t : ℂ) • ActionMap (FloorMix Q u γ (P⁻¹ t) p A) (ManyInset Q Z)) +
      ∑ j, (p i j : ℂ) • ManyInset Q (ActionMap (A i j) Z) =
        ActionMap (FloorSuper m U Q R γ) (ManyInset Q Z) := by
  let F := ActionMap (FloorSuper m U Q R γ) (ManyInset Q Z)
  let G := fun v => ∑ j, (p v j : ℂ) • ManyInset Q (ActionMap (A v j) Z)
  simp only [row_apply,many_restrict_super]
  change reportMix P (reportMix P⁻¹ (fun v => F - G v)) i + G i = F
  rw [report_mix_mul,Matrix.mul_nonsing_inv P hinv,report_mix_id,sub_add_cancel]

end NoncommutingTargetRates
