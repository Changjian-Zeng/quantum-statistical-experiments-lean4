import QuantumCommon.Pairs

/-! A consumed classical flag suffices to repair a one-sided perturbation.
The reset state does not depend on the perturbation parameter. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker MatrixOrder ComplexOrder

variable {ι ο τ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
    [Fintype τ] [DecidableEq τ]

/-- A measured flag selects one of the prescribed CPTP maps. -/
theorem controlled_channel (D : τ → CPTPMap ι ο) :
    ∃ Φ : CPTPMap (ι × τ) ο, ∀ (X : Matrix ι ι ℂ) (p : τ → ℝ),
      Φ.apply (X ⊗ₖ diagLaw p) = ∑ t, (p t : ℂ) • (D t).apply X := by
  let V : τ → Matrix ι (ι × τ) ℂ := fun t =>
    Matrix.of fun a z => (1 : Matrix (ι × τ) (ι × τ) ℂ) (a,t) z
  have hs : ∑ t, (V t)ᴴ * V t = 1 := by
    ext a b
    have h := congrArg (fun M : Matrix (ι × τ) (ι × τ) ℂ => M a b)
      (show (1 : Matrix (ι × τ) (ι × τ) ℂ)ᴴ * 1 = 1 by simp)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply] at h
    simp only [V, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact h
  have hv (t : τ) (X : Matrix ι ι ℂ) (p : τ → ℝ) :
      V t * (X ⊗ₖ diagLaw p) * (V t)ᴴ = (p t : ℂ) • X := by
    ext a b
    simp [V, Matrix.mul_apply, Matrix.one_apply, diagLaw, mul_comm]
  let F := fun z : Σ t, Fin (D t).krausLen => (D z.1).kraus z.2 * V z.1
  let e := Fintype.equivFin (Σ t, Fin (D t).krausLen)
  have hf : ∑ j, (F (e.symm j))ᴴ * F (e.symm j) = 1 := by
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sigma, F, kraus_gram, hs]
  refine ⟨{ krausLen := Fintype.card (Σ t, Fin (D t).krausLen),
            kraus := fun j => F (e.symm j), trace_preserving := hf }, ?_⟩
  intro X p
  change ∑ j, F (e.symm j) * (X ⊗ₖ diagLaw p) * (F (e.symm j))ᴴ = _
  rw [← e.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← CPTPMap.apply_smul, ← hv, kraus_outputs]
  simp only [F, Equiv.symm_apply_apply]

private theorem matrix_units_sum (X : Matrix ι ι ℂ) :
    (∑ i : ι, ∑ j : ι, single i j (1 : ℂ) * X * single j i 1) = X.trace • (1 : Matrix ι ι ℂ) := by
  ext a b
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and,
    Matrix.trace, Matrix.one_apply]

/-- Discard and prepare a state, including singular states. -/
theorem replacement_channel (R : Matrix ι ι ℂ) (hr : IsQuantumState R) :
    ∃ Φ : CPTPMap ι ι, ∀ X, Φ.apply X = X.trace • R := by
  let S := CFC.sqrt R
  have hS : S * Sᴴ = R := by
    have hp : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)
    rw [hp.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self R hr.1.nonneg
  let K := fun z : ι × ι => S * single z.1 z.2 (1 : ℂ)
  let e := Fintype.equivFin (ι × ι)
  have hk : ∑ j, (K (e.symm j))ᴴ * K (e.symm j) = 1 := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [K, Equiv.symm_apply_apply, conjTranspose_mul, conjTranspose_single, star_one]
    rw [Finset.sum_comm]
    have h := matrix_units_sum (Sᴴ * S)
    rw [trace_mul_comm, hS, hr.2, one_smul] at h
    simpa only [Matrix.mul_assoc] using h
  refine ⟨{ krausLen := Fintype.card (ι × ι),
            kraus := fun j => K (e.symm j), trace_preserving := hk }, ?_⟩
  intro X
  change ∑ j, K (e.symm j) * X * (K (e.symm j))ᴴ = _
  rw [← e.sum_comp, Fintype.sum_prod_type]
  calc
    _ = S * (∑ i : ι, ∑ j : ι, single i j (1 : ℂ) * X * single j i 1) * Sᴴ := by
      simp only [K, Equiv.symm_apply_apply, conjTranspose_mul, conjTranspose_single, star_one,
        Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
    _ = _ := by rw [matrix_units_sum, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hS]

def repairDelta (c e : ℝ) := e * (c - 1) / (1 + e * (c - 1))

def repairPerturb (B A : Matrix ι ι ℂ) (e : ℝ) :=
  ((1 - e : ℝ) : ℂ) • B + (e : ℂ) • A

def repairReset (B A : Matrix ι ι ℂ) (c : ℝ) :=
  (((c - 1)⁻¹ : ℝ) : ℂ) • ((c : ℂ) • B - A)

theorem repairDelta_range (c e : ℝ) (hc : 1 < c) (he : 0 ≤ e) :
    0 ≤ repairDelta c e ∧ repairDelta c e < 1 := by
  have ht : 0 ≤ e * (c - 1) := mul_nonneg he (sub_nonneg.mpr hc.le)
  exact ⟨div_nonneg ht (by linarith), (div_lt_one (by linarith : 0 < 1 + e * (c - 1))).mpr
    (by linarith)⟩

omit [DecidableEq ι] in
theorem repairPerturb_state (B A : Matrix ι ι ℂ) (e : ℝ)
    (hb : IsQuantumState B) (ha : IsQuantumState A) (he : 0 ≤ e) (he' : e ≤ 1) :
    IsQuantumState (repairPerturb B A e) := by
  constructor
  · exact (hb.1.smul (by exact_mod_cast sub_nonneg.mpr he' :
      (0 : ℂ) ≤ ((1 - e : ℝ) : ℂ))).add (ha.1.smul (by exact_mod_cast he : (0 : ℂ) ≤ e))
  · simp [repairPerturb, hb.2, ha.2]

omit [DecidableEq ι] in
theorem repairReset_state (B A : Matrix ι ι ℂ) (c : ℝ)
    (hb : IsQuantumState B) (ha : IsQuantumState A) (hc : 1 < c)
    (hdom : LoewnerLE A ((c : ℂ) • B)) : IsQuantumState (repairReset B A c) := by
  constructor
  · have ht : 0 ≤ (c - 1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hc.le)
    exact Matrix.PosSemidef.smul hdom (by exact_mod_cast ht : (0 : ℂ) ≤ ((c - 1)⁻¹ : ℝ))
  · have hn : (c : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_pos.mpr hc).ne'
    simp [repairReset, hb.2, ha.2, hn]

omit [Fintype ι] [DecidableEq ι] in
theorem repair_identity (B A : Matrix ι ι ℂ) (c e : ℝ) (hc : 1 < c) (he : 0 ≤ e) :
    ((1 - repairDelta c e : ℝ) : ℂ) • repairPerturb B A e +
      (repairDelta c e : ℂ) • repairReset B A c = B := by
  have ht : 0 ≤ e * (c - 1) := mul_nonneg he (sub_nonneg.mpr hc.le)
  have hn : (c : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_pos.mpr hc).ne'
  have hm : 1 + (e : ℂ) * (c - 1) ≠ 0 := by
    exact_mod_cast (by linarith : 0 < 1 + e * (c - 1)).ne'
  ext a b
  simp only [repairPerturb, repairDelta, repairReset, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- The classical flag is consumed. On zero the input is passed through, on
one a fixed state is prepared. Only the perturbed row can carry a one. -/
theorem flag_repair (B A : Matrix ι ι ℂ) (c e : ℝ)
    (hb : IsQuantumState B) (ha : IsQuantumState A) (hc : 1 < c)
    (hdom : LoewnerLE A ((c : ℂ) • B)) (he : 0 ≤ e) (he' : e ≤ 1) :
    Exact (fun i : Fin 2 => ![repairPerturb B A e,A] i ⊗ₖ
      diagLaw (![![1-repairDelta c e,repairDelta c e],![1,0]] i)) ![B,A] := by
  obtain ⟨Ψ,hΨ⟩ := replacement_channel _ (repairReset_state B A c hb ha hc hdom)
  obtain ⟨Φ,hΦ⟩ := controlled_channel ![CPTPMap.id ι, Ψ]
  refine ⟨Φ, ?_⟩
  intro i
  rw [hΦ, Fin.sum_univ_two]
  fin_cases i
  · simpa [CPTPMap.id_apply, hΨ, (repairPerturb_state B A e hb ha he he').2] using
      repair_identity B A c e hc he
  · simp [CPTPMap.id_apply]

end QuantumCommon
