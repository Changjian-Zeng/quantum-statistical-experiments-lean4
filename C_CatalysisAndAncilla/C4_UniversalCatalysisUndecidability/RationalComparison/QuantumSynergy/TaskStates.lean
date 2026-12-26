import QuantumSynergy.TaskData

/-! The diagonal task is faithful on both sides for every number of
hypotheses at least three. The common input symbol has mass at least 1/h. -/
namespace QuantumSynergy
open Matrix CatalystCenterPetz

variable {h : ℕ} (q : ℕ)

private theorem common_bound (hh : 3 ≤ h) : 1/(h:ℝ) ≤ common q h := by
  have hr : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have hp : 0 < (h : ℝ) := by linarith
  have hm : 0 < (h : ℝ) - 1 := by linarith
  have hi : 1/(h:ℝ) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have hs : small q h ≤ (1/(h:ℝ))^2 :=
    pow_le_pow_of_le_one (by positivity) hi (by nlinarith)
  have cancel : 1/(h:ℝ) * h = 1 := div_mul_cancel₀ _ hp.ne'
  have hs' : small q h * h ≤ 1/(h:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hs hp.le).trans ?_
    rw [pow_two,mul_assoc,cancel,mul_one]
  unfold common large
  rw [le_sub_iff_add_le,le_div_iff₀ hm]
  linarith only [cancel,hs']

private theorem peak_distinct (hh : 3 ≤ h) : small q h < peak q h := by
  have hr : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have pos : 0 < common q h := lt_of_lt_of_le (by positivity) (common_bound q hh)
  have e : peak q h - small q h = ((h:ℝ) - 2) * common q h := by
    unfold peak common
    ring
  exact sub_pos.mp (e.symm ▸ mul_pos (by linarith : 0 < (h:ℝ) - 2) pos)

theorem task_parameters (hh : 3 ≤ h) :
    1/(h:ℝ) ≤ common q h ∧ large q h ≤ 1 ∧
    (∀ i : Fin h, ∀ x, 0 < inputLaw q i x) ∧ (∀ i y : Fin h, 0 < outputLaw q i y) := by
  have hr : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have hs : 0 < small q h := by unfold small; positivity
  have hc : 0 < common q h := lt_of_lt_of_le (by positivity) (common_bound q hh)
  have hl : 0 < large q h := hs.trans (sub_pos.mp hc)
  have hp := hs.trans (peak_distinct q hh)
  refine ⟨common_bound q hh, ?_, ?_, ?_⟩
  · unfold large
    rw [div_le_iff₀ (by linarith : 0 < (h:ℝ)-1)]
    linarith
  · intro i x
    unfold inputLaw
    split_ifs <;> assumption
  · intro i y
    unfold outputLaw
    split <;> assumption

private theorem one_exception (i : Fin h) (a b : ℝ) :
    (∑ j : Fin h, if j = i then a else b) = a + ((h:ℝ)-1)*b := by
  have e (j : Fin h) : (if j = i then a else b) =
      (if j = i then a-b else 0) + b := by split <;> ring
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

private theorem masses (hh : 3 ≤ h) (i : Fin h) :
    ∑ x, inputLaw q i x = 1 ∧ ∑ y, outputLaw q i y = 1 := by
  have hr : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have bal : ((h:ℝ)-1) * large q h = 1 - small q h :=
    mul_div_cancel₀ _ (by linarith : (h:ℝ)-1 ≠ 0)
  constructor
  · rw [Fin.sum_univ_succ]
    simp only [inputLaw,ite_true,Fin.succ_ne_zero,ite_false,Fin.succ_inj]
    rw [one_exception]
    unfold common peak
    linarith only [bal]
  · unfold outputLaw
    rw [one_exception,bal]
    ring

theorem task_states (hh : 3 ≤ h) :
    IsFaithfulExperiment (sourceAt q h) ∧ Function.Injective (sourceAt q h) ∧
    IsFaithfulExperiment (targetAt q h) := by
  obtain ⟨_,_,hp,hq⟩ := task_parameters q hh
  refine ⟨fun i => ⟨isPD_diagonal_real (hp i),?_⟩, ?_,
    fun i => ⟨isPD_diagonal_real (hq i),?_⟩⟩
  · simp [sourceAt,Matrix.trace_diagonal,← Complex.ofReal_sum,(masses q hh i).1]
  · intro i j eq
    by_contra ne
    have e := congrArg (fun M => M i.succ i.succ) eq
    simp [sourceAt,inputLaw,ne] at e
    exact (peak_distinct q hh).ne' e
  · simp [targetAt,Matrix.trace_diagonal,← Complex.ofReal_sum,(masses q hh i).2]

end QuantumSynergy
