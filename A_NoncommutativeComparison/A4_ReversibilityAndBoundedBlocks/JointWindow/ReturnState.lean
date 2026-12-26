import ReturnMarginal

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {α : Type} [Fintype α] [DecidableEq α]

theorem state_cap {X : Matrix α α ℂ} (hx : IsQuantumState X) :
    ‖X‖ ≤ ‖(1 : Matrix α α ℂ)‖ := by
  apply CStarAlgebra.norm_le_norm_of_le_of_nonneg _ hx.1.nonneg
  simpa [hx.2] using (loewnerLE_iff_le _ _).mp (psd_le_trace_re_smul_one hx.1)

theorem closed_states : IsCompact {X : Matrix α α ℂ | IsQuantumState X} := by
  have eq : {X : Matrix α α ℂ | IsQuantumState X} =
      {X | 0 ≤ X} ∩ {X | X.trace = 1} := by
    ext X
    simp [IsQuantumState,Matrix.nonneg_iff_posSemidef]
  apply (isCompact_closedBall (0 : Matrix α α ℂ) ‖(1 : Matrix α α ℂ)‖).of_isClosed_subset
  · rw [eq]
    exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_eq continuous_id.matrix_trace continuous_const)
  intro X hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact state_cap hx

omit [DecidableEq α] in
theorem finite_mean_state {s : ℕ} (hs : 0 < s) (x : ℕ → Matrix α α ℂ)
    (hx : ∀ i, IsQuantumState (x i)) :
    IsQuantumState ((s : ℝ)⁻¹ • ∑ i ∈ Finset.range s, x i) := by
  constructor
  · exact (Matrix.posSemidef_sum _ fun i _ => (hx i).1).smul (by positivity : (0:ℝ) ≤ (s:ℝ)⁻¹)
  · rw [trace_smul,trace_sum,Finset.sum_congr rfl (fun i _ => (hx i).2),
      Finset.sum_const,Finset.card_range,Complex.real_smul]
    simp [hs.ne']

theorem density_fixed_point (F : Matrix α α ℂ →ₗ[ℝ] Matrix α α ℂ)
    (maps : ∀ X, IsQuantumState X → IsQuantumState (F X))
    (P : Matrix α α ℂ) (hp : IsQuantumState P) :
    ∃ X, IsQuantumState X ∧ F X = X := by
  let v : ℕ → Matrix α α ℂ := fun i => F^[i] P
  have hv : ∀ i, IsQuantumState (v i) := by
    intro i
    induction i with
    | zero => exact hp
    | succ i ih =>
      rw [show v (i+1) = F (v i) from Function.iterate_succ_apply' F i P]
      exact maps _ ih
  have fc : Continuous (fun X => ‖F X - X‖) :=
    (F.continuous_of_finiteDimensional.sub continuous_id).norm
  obtain ⟨X,hx,best⟩ := closed_states.exists_isMinOn ⟨P,hp⟩ fc.continuousOn
  refine ⟨X,hx,?_⟩
  by_contra hne
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨s,hs⟩ := exists_nat_gt ((‖(1 : Matrix α α ℂ)‖ + ‖P‖) / ‖F X - X‖)
  have sp : 0 < (s:ℝ) := lt_of_le_of_lt (by positivity) hs
  have hi := best (finite_mean_state (by exact_mod_cast sp : 0 < s) v hv)
  have step (i : ℕ) : F (v i) = v (i+1) := (Function.iterate_succ_apply' F i P).symm
  have eq : F (∑ i ∈ Finset.range s, v i) - ∑ i ∈ Finset.range s, v i = v s - P := by
    rw [map_sum,← Finset.sum_sub_distrib]
    simp_rw [step]
    exact Finset.sum_range_sub v s
  change ‖F X - X‖ ≤ ‖F ((s:ℝ)⁻¹ • ∑ i ∈ Finset.range s, v i) -
    (s:ℝ)⁻¹ • ∑ i ∈ Finset.range s, v i‖ at hi
  rw [map_smul,← smul_sub,eq,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (s:ℝ)⁻¹),
    le_inv_mul_iff₀ sp] at hi
  have bd := (norm_sub_le (v s) P).trans (add_le_add (state_cap (hv s)) le_rfl)
  exact (not_lt_of_ge (hi.trans bd)) ((div_lt_iff₀ hpos).mp hs)

variable {F E : Type} [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]

def inducedMap (Φ : CPTPMap (F × α) (E × α)) (ρ : Matrix F F ℂ) :
    Matrix α α ℂ →ₗ[ℝ] Matrix α α ℂ where
  toFun X := auxMarginal (Φ.apply (ρ ⊗ₖ X))
  map_add' X Y := by
    rw [kronecker_add,Φ.apply_add]
    ext i j
    simp [auxMarginal,Finset.sum_add_distrib]
  map_smul' c X := by
    change auxMarginal (Φ.apply (ρ ⊗ₖ (c • X))) =
      c • auxMarginal (Φ.apply (ρ ⊗ₖ X))
    rw [← Complex.coe_smul,← Complex.coe_smul,kronecker_smul,Φ.apply_smul]
    ext i j
    simp [auxMarginal,Finset.mul_sum]

theorem steady_state {b : ℕ} [NeZero b]
    (Φ : CPTPMap (F × Fin b) (E × Fin b)) {ρ : Matrix F F ℂ} (hρ : IsQuantumState ρ) :
    ∃ ω, IsQuantumState ω ∧ auxMarginal (Φ.apply (ρ ⊗ₖ ω)) = ω := by
  refine density_fixed_point (inducedMap Φ ρ) ?_ ((b:ℝ)⁻¹ • (1 : Matrix (Fin b) (Fin b) ℂ)) ?_
  · intro X hx
    apply aux_marginal_state
    apply Φ.apply_isQuantumState
    exact ⟨hρ.1.kronecker hx.1, by rw [trace_kronecker,hρ.2,hx.2,one_mul]⟩
  · constructor
    · exact Matrix.PosSemidef.one.smul (by positivity : (0:ℝ) ≤ (b:ℝ)⁻¹)
    · rw [trace_smul,trace_one,Fintype.card_fin,Complex.real_smul]
      simp [NeZero.ne b]

end LieMemory
