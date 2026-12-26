import QuantumSpectral.OrbitTest
import QuantumSpectral.PositiveHull

/-! Compactness of the normalized symmetric representatives of homogeneous forms. -/
noncomputable section
namespace QuantumSpectral.Positive
open Matrix Set ZeroInterDuality
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {m : ℕ}

def unitForms (T : Set (Space m)) (n : ℕ) (r : ℝ) : Set (Space (m^n)) :=
  {V | V ∈ symSubalg m n ∧ ∀ Y ∈ gramSet (augmentedTests T r), ‖evalWord n V Y‖ ≤ 1}

theorem forms_nonempty (T : Set (Space m)) (n : ℕ) (r : ℝ) :
    (unitForms T n r).Nonempty :=
  ⟨0, (isUnitalStarSubalg_symSubalg m n).zero_mem, fun _ _ => by simp [evalWord]⟩

private theorem forms_closed (T : Set (Space m)) (n : ℕ) (r : ℝ) :
    IsClosed (unitForms T n r) := by
  have hs := isUnitalStarSubalg_symSubalg m n
  let W : Submodule ℂ (Space (m^n)) :=
    { carrier := symSubalg m n
      zero_mem' := hs.zero_mem
      add_mem' := hs.add_mem
      smul_mem' := hs.smul_mem }
  have he : unitForms T n r = (W : Set (Space (m^n))) ∩
      ⋂ Y ∈ gramSet (augmentedTests T r), {V | ‖evalWord n V Y‖ ≤ 1} := by
    ext V
    simp only [unitForms, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rfl
  rw [he]
  refine W.isClosed_of_finiteDimensional.inter (isClosed_iInter fun Y =>
    isClosed_iInter fun _ => isClosed_le ?_ continuous_const)
  unfold evalWord
  fun_prop

/-- The missing trace can be supplied by any fixed normalized state. -/
theorem gram_subunit {X Y : Space m} (hx : X ∈ flatStates m) (hy : sq Y ≤ 1)
    (T : Set (Space m)) (r : ℝ) : Y ∈ gramSet (augmentedTests T r) := by
  have hp := posSemidef_self_mul_conjTranspose Y
  have ht : (Y * Yᴴ).trace = (sq Y : ℂ) := by
    rw [Matrix.trace_mul_comm]
    exact Complex.ext rfl (Complex.nonneg_iff.mp
      (posSemidef_conjTranspose_mul_self Y).trace_nonneg).2.symm
  have h := hx.1.smul (sub_nonneg.mpr hy)
  refine ⟨Y * Yᴴ + (1 - sq Y) • X, Or.inl ⟨hp.add h, ?_⟩,
    le_add_of_nonneg_right h.nonneg⟩
  rw [trace_add, trace_smul, hx.2, Complex.real_smul, mul_one, ht, Complex.ofReal_sub,
    Complex.ofReal_one, add_comm, sub_add_cancel]

theorem forms_compact_all {X : Space m} (hx : X ∈ flatStates m)
    (T : Set (Space m)) (n : ℕ) (r : ℝ) : IsCompact (unitForms T n r) := by
  apply (isCompact_closedBall (0 : Space (m^n)) (Real.sqrt (overhead m n))).of_isClosed_subset
    (forms_closed T n r)
  intro V hV
  have h := symmetric_bound V hV.1 (b := 1)
    (fun Y hy => hV.2 Y (gram_subunit hx hy T r))
  rw [one_pow, mul_one, frobenius_square] at h
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg V)]
  exact Real.sqrt_le_sqrt h

theorem forms_compact {X : Space m} (hx : X ∈ flatStates m) (T : Set (Space m))
    {n : ℕ} (hn : 0 < n) (r : ℝ) : IsCompact (unitForms T n r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact forms_compact_all hx T (k+1) r

end QuantumSpectral.Positive
