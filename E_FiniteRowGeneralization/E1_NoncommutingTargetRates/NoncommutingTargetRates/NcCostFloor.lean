import NcCostExtend
import NcFloorShuffle

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert

variable (U Q : Type) [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {γ M : ℝ}

scoped notation "NoiseSlot" => (fun (U Q : Type) [Fintype U] [DecidableEq U]
    [Fintype Q] [DecidableEq Q] =>
  FloorSlot (LinearMap.smulRight (Matrix.traceLinearMap (U ⊕ Q) ℂ ℂ) (FloorTau U Q)))

omit [Fintype Q] [DecidableEq Q] in
theorem floor_tau_entry (x y : U ⊕ Q) : ‖FloorTau U Q x y‖ ≤ 1 := by
  have hi : (Fintype.card U : ℝ)⁻¹ ≤ 1 := by
    by_cases hu : Fintype.card U = 0
    · simp [hu]
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_ne_zero hu)
  dsimp only
  rw [Matrix.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_right (by positivity) ?_).trans hi
  rcases x with a | a <;> rcases y with b | b <;> simp [Matrix.one_apply]
  split <;> simp

theorem noise_slot_bound (x y : (U ⊕ Q) × (U ⊕ Q)) :
    ‖NoiseSlot U Q x y‖ ≤ 5 := by
  obtain ⟨i,j⟩ := y
  change ‖((Matrix.single i j (1:ℂ)).trace • FloorTau U Q) x.1 x.2‖ ≤ 5
  by_cases hij : i = j
  · subst j
    rw [Matrix.trace_single_eq_same,one_smul]
    exact (floor_tau_entry U Q _ _).trans (by norm_num)
  rw [Matrix.trace_single_eq_of_ne _ _ _ hij,zero_smul]
  simp

theorem noise_slot_eq (γ : ℝ) :
    FloorSlot (FloorMap U Q γ) = ((1-γ:ℝ):ℂ) • (1 : Sq ((U ⊕ Q) × (U ⊕ Q))) +
      (γ:ℂ) • NoiseSlot U Q := by
  ext ⟨i,j⟩ ⟨a,b⟩
  change (FloorMap U Q γ (Matrix.single a b 1)) i j = _
  rw [floor_map_apply]
  simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,
    Matrix.single_apply,Matrix.one_apply,Prod.mk.injEq]
  congr 2
  · simp [eq_comm]

theorem floor_letter_cost (h : 1 ≤ M) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    LetterCost M (FloorSlot (FloorMap U Q γ))
      (1 + DimCd (Fintype.card (U ⊕ Q)) * M * γ) := by
  have hc := (LetterCost.entry h (noise_slot_bound U Q)).mono
    (mul_le_mul_of_nonneg_right (dim_cd_entry _) (zero_le_one.trans h))
  rw [noise_slot_eq]
  refine ((LetterCost.one.smul ((1-γ:ℝ):ℂ)).add (hc.smul (γ:ℂ))).mono ?_
  rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hg,abs_of_nonneg (sub_nonneg.mpr hg')]
  linarith only [hg]

end NoncommutingTargetRates
