import NcFloorChannel

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {D U R ι κ : Type} [Fintype ι] [Fintype κ]
    [Fintype D] [Fintype U] [DecidableEq D] [DecidableEq U] [DecidableEq R] {m : ℕ}

scoped notation "FloorWeighted" => (fun {D ι κ : Type} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (p : ι → κ → ℝ) (F : ι → κ → Sq D) =>
  (∑ i, (q i : ℂ) • ∑ j, (p i j : ℂ) • F i j : Sq D))

theorem floor_combo_bound (E : ι → κ → Sq D)
    (q : ι → ℝ) (p : ι → κ → ℝ) {a b f : ℝ}
    (hq : ∑ i, |q i| ≤ a) (hp : ∀ i, ∑ j, p i j ≤ b)
    (h₀ : ∀ i j, 0 ≤ p i j) (hb : 0 ≤ b) (hf : 0 ≤ f)
    (he : ∀ i j, 0 < p i j → ‖E i j‖ ≤ f) :
    ‖FloorWeighted q p E‖ ≤ a * (b*f) := by
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hq (mul_nonneg hb hf)))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (hp i) hf))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rcases (h₀ i j).eq_or_lt with h|h
  · simp [← h]
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
  exact mul_le_mul_of_nonneg_left (he i j h) h.le

omit [DecidableEq D] in
theorem floor_weight_sandwich (q : ι → ℝ) (p : ι → κ → ℝ)
    (C : Sq D) (E : ι → κ → Sq D) :
    C * FloorWeighted q p E * Cᴴ = FloorWeighted q p (fun i j => C * E i j * Cᴴ) := by
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem floor_mix_choi (Q : Type) [Fintype Q] [DecidableEq Q] (h : U)
    (γ : ℝ) (q : ι → ℝ) (p : ι → κ → ℝ) (T : ι → κ → Super m U R Unit) :
    FloorChoi (FloorMix Q h γ q p T) =
      (∑ i, q i) • FloorChoi (FloorSuper m U Q R γ) -
      FloorWeighted q p (fun i j => FloorChoi (ExtendSlots (LiftSlot Q h) (T i j))) := by
  ext x y
  simp only [Matrix.of_apply,Matrix.sum_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_sub,sum_sub_distrib,← Complex.ofReal_sum,Complex.real_smul,smul_eq_mul,
    ← sum_mul]

end NoncommutingTargetRates
