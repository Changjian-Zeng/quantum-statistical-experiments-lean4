import SpcTree

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open scoped Classical
variable {D T : Type} [Fintype D] [DecidableEq D] [Fintype T] {m : ℕ}

omit [DecidableEq D] in
theorem factor_tail (R Y P σ : Sq D) (hy : P * Y = Y) {B e : ℝ}
    (hY : ‖(Rᴴ * R * Y).trace‖ ≤ B) (hσ : ‖(Rᴴ * R * σ).trace‖ ≤ B)
    (he : 0 ≤ e) (he' : e ≤ 1) :
    ‖(Rᴴ * R * ((1-e) • Y + e • σ)).trace‖ ≤ B * e ^ (if R * P = 0 then 1 else 0 : ℕ) := by
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_smul,trace_smul]
  split
  · rename_i h
    have hz : Rᴴ * R * Y = 0 := by
      rw [← hy,← Matrix.mul_assoc,Matrix.mul_assoc _ R,h,Matrix.mul_zero,Matrix.zero_mul]
    rw [hz,trace_zero,smul_zero,zero_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg he,
      pow_one,mul_comm]
    exact mul_le_mul_of_nonneg_right hσ he
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr he'),abs_of_nonneg he,pow_zero,mul_one]
  nlinarith only [mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr he'),
    mul_le_mul_of_nonneg_left hσ he]

omit [DecidableEq D] in
theorem word_tail (A : Fin m → Sq D) (P Y σ : Sq D) (hy : P * Y = Y) {B e : ℝ}
    (hY : ∀ j, ‖((A j)ᴴ * A j * Y).trace‖ ≤ B) (hσ : ∀ j, ‖((A j)ᴴ * A j * σ).trace‖ ≤ B)
    (hB : 1 ≤ B) (he : 0 ≤ e) (he' : e ≤ 1) {k : ℕ} (hk : k ≤ HitCount P A) :
    ((SlotTensor A)ᴴ * SlotTensor A * Tens m ((1-e) • Y + e • σ)).trace.re ≤ B ^ m * e ^ k := by
  rw [slot_tensor_star,slot_tensor_mul,slot_tensor_mul,slot_tensor_trace]
  apply (Complex.re_le_norm _).trans
  rw [norm_prod]
  apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ =>
    factor_tail (A j) Y P σ hy (hY j) (hσ j) he he')).trans
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he he' hk) (by positivity)

omit [DecidableEq D] in
theorem single_bound (Y : T → Sq D) (σ : Sq D) (R : Finset T → Unit ⊕ T → Sq D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ s a i, ‖((R s a)ᴴ * R s a * Y i).trace‖ ≤ B ∧
      ‖((R s a)ᴴ * R s a * σ).trace‖ ≤ B := by
  let f (b : Finset T × (Unit ⊕ T) × T) :=
    let A := R b.1 b.2.1
    max ‖(Aᴴ * A * Y b.2.2).trace‖ ‖(Aᴴ * A * σ).trace‖
  obtain ⟨b,h⟩ := (Set.finite_range f).bddAbove
  exact ⟨max 1 b,le_max_left _ _,fun s a i =>
    max_le_iff.mp ((h (Set.mem_range_self (f := f) (s,a,i))).trans (le_max_right 1 b))⟩

end SupportCompletion
